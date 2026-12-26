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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 40134926016521)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 117108257235077)) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 85231410240267290920763402))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793617)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 23641983311875)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 125905424130211))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)))))) (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 31338833174537) (leaf 31338833158153)) (.fork (leaf 57727112224777) (.fork (leaf 57728186064937) (leaf 57728185999369)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (leaf 128104447402121))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 58826892337187)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082649251) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688745))))) (.fork (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 106114751783081) (leaf 132503030849705)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751733905)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 31339638579221) (leaf 31339638464533)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 1499191) (.fork (leaf 105015642742935) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 66524279119913) (leaf 94300641436780481776779288)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94905178124558541550665770) (leaf 9224227823600260169882)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 106115557187765) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 1564735)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 1581121) (.fork (leaf 106115557171377) (leaf 106115557171361)))))) (.fork (.fork (.fork (.fork (leaf 106115557105825) (leaf 9445602264933327044768)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343))) (.fork (.fork (leaf 4899528711) (leaf 5839118407)) (.fork (leaf 6912860231) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 5167996939)))) (.fork (.fork (.fork (leaf 6107521035) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 138003676356811)) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928845) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202833862871)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 61029808365639) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913489)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192074417) (.fork (leaf 132507057660081) (leaf 132506789224625)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483732693)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889492573) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3326217))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3490065))))) (.fork (.fork (.fork (leaf 3424531) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3326229))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3375401) (leaf 3408169)))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))))) (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3178809))))) (.fork (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (.fork (leaf 3424599) (leaf 3490135)))))) (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3277145) (leaf 3359067))) (.fork (.fork (leaf 3490139) (leaf 3178845)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3178857) (leaf 3244399)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 647175) (.fork (leaf 1105999) (leaf 14227767303)))))) (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 647179) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 86871887822876))) (.fork (.fork (leaf 92369446043676) (leaf 95667980976156)) (.fork (leaf 98966515908636) (.fork (leaf 10469629980) (leaf 13892812828)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436))) (.fork (.fork (leaf 136349911810076) (leaf 139648446742556)) (.fork (leaf 92369580261406) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967723868206)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 139650057355316))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 3] (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.upC 19 0 [23, 27, 51] (by decide)),(m.upC 19 0 [27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩,⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [44, 4] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 2 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,46182978195472,151736094461969,81369497767954,151738241945619,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,362878838411290,433247582588955,433251877556252,59379265671199,340888606314528,340889143185441,393666775060514,94567933251619,367281180872740,376077273894949,376077810765862,499224186818599,21208797224,19596021801,23356477482,27651444779,23354118188,27649085485,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,57718050870,62013018167,195732667797561,230917039886394,195734815412283,230919187501116,178140479787069,230921334984766,230917037920319,459649822396480,477242008440897,512426380529730,442056560644163,477244156055620,512428528144453,459649820430406,512430675628103,477242006474824,512426378563657,28725121098,20669894731,24427991116,28722958413,398961164933269543421546575,55572861008,58794086481,63089053778,55033827411,58794152020,63089119317,63089512534,63086891095,34536232497912903700569,178141553659994,239718501879899,204529832726620,459650896138333,486040249208926,521224621297759,459650894303328,486039175204961,521223547293794,450852653797475,521227842523236,486039173369957,21745864807,25503961193,29798928491,56109797485,59867893871,64162861169,55570829427,32174977212080062009460,208931102888053,490440443531382,477245765030007,490439904563320,543216462696569,490441517404282,486042931925115,552014705430652,490440978436221,244119770468478,244119233466495,525629111111808,543221297156225,512434432610434,525628572143747,543220758188164,244120844341381,244120305373318,525630184984711,552018464051336,521231599505545,552019000922250,525629646016651,516831405510796,31947657357,33021399182,31410196623,31409672336,31408623761,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,302267762492004626020765866,274910391472299,266113224183980,266113223659693,266113222611118,274909317206191,274909316681904,274909315633329,257312835670194,257312834621619,257308539654324,547622564827317,547622564303030,547622563254455,538822176313528,538822175264953,279308438048954,266113761120443,266113760596156,279307900653757,279307900129470,560817778692287,547623101763776,547623101239489,547623100190914,560817239724229,543220758712518,543216463745223,279309511921864,274910928015561,274910927491274,274910926442699,279308974002380,279308972953805,556420267086031,560818315170000,560818314645713,560818313597138,552017925607635,552013630640340,30507002302834934255472677865918679,3723878398533908715133967536345,35421856273850892062942,33946116849130403926241,35421892403824187412708,295012731564574974149791974,394127675786517427570020585,3367337155829698736959615799530,1851340786573205404646491160354512563736811,251482546378130106297258221,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,7248122114,11543089412,37853958406,38390829320,41612054794,45907022092,129756600832269,116561923903758,116561923379471,402469848453392,411266478346513,402469311058194,402469310533907,411265404080404,411265403556117,391704363136410020340699414,391706724319651455163306263,33650680691584670011672,31289353326164871090457,33650536567599693697306,394124871286943072905269531,33945864629959086248220,191337842970909,200133935993118,186939257491743,472847183614240,481643276636449,468448598135074,481642737668387,226526510551332,235322603573541,222127925072166,508035851194663,516831944216872,503637265715497,508035312226603,516831405248812,101210296622,37635807919851809476912,2079965361398734984301899256114,111947714867,110337102132,110876397877,20203726429766389912307142815322427,114094936380,4209126706414113260082641113405,473913975381508598435877182,494455678061052546466844992,2297839181240535331792960917825,24339961177119318538449310005236035,2535534551182010454857556201796,2535592586705838546643873730886,2139382855178826834701491671367,113021456712,82956423497,116241895754,102822875467,696982703006230876627884922821027457634639,301056917940763964056211793,251485055297462513474867540,291385511383846930658562392,36750364204313750999386,228513546299462681098326364,85080409585223917500413821525277938013,278084965896596592349352287,3268312835528038054057002471777,291386101679666085457367395,102286266725,113023684966,233350578031698462420898151,297423793991242605182685545,308311653576219430940381547,28042366043830084112749,229723062631056051436032366,2535609505025548435034754519410,478750269027835068952154483,484784271504135513069195637,2535534551181992440463342178679,102285480313,696981374102783342633197795423551758406011,3819501137640591741,3773396000105323967912179667326,2535602251470738818255721337216,301050571450086497807700353,308304126367774272855937410,2525627403204806843238224007555,113022505348,2535609513438380717716632736133,37783417958417406103943,3783299521305122794240196153736,470287788290532664729211278,105505984912,20771653705709708188292620749050259,470277161668759962972721556,67797605706495997883648211980384342424,309522645683378482124132761,309522645683378482929439130,299846663739403247293075867,2139382857244862184151906390429,102283776414,233348806621753069284561312,28484961770008722477474,2416744297419774144189433156003,309522645683402684265075108,20771653687573164220604610439745958,309521760131563359674536359,2535534551181848309879687385512,233350725533615477018628522,27009186215327559356843,302266581756288517379789228,105505788333,3723877189608053071708579172783,309521760077484981921518001,309521760077451992008266162,170161387157184808187556202357419348407,309522645521242299274334649,102823268794,461828407236833154376339900,3763492480381354750471275680191,309522645521242297663721924,10304702164991478401066422056653253,4169522301286625155102571368903,111948763592,302259497323744320362975689,28883300220580992939598538756723146,301056475002715806500065740,309522645683343297752043981,10304702166201142054406405964435921,20771653702081897369456455469699544,3050424501049752422387882791385,37783526058004213338587,102286004701,3773395998924588214412358717918,37192671763905632932320,111950074344,4129922732009881355041239863785,3793203041324257920268678074858,102284038635,4119932157671932372313973199340,81345679853,309522645737421677652578798,2535534550296548722723844035055,2535602259293131203978389131760,3525801946881099906468214346225,20771653668229170118764887961440754,2535534548968130914852006564339,25475964356764217491936660864537077,82956292598,3525797111177821447951515521527,37634727005355653272056,114095002105,112487010810,290166991942058345046610428,3723878399419406515654096589309,1881880445346907620353327534590,101211345407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57024376967640528973238389797894965484158314703554059989359567108985155727776665701400453852644465281679553859116089799637824048455374438799064571558312572060586201960885631288308117962518622958764275719606028733762118537702855696077017571153632134579870357224172593020439448794386219651744768471055946395822421028460322915611702123643826530195430926847795601704085558434829069656559044794132644784853851974523725065904923628194924712851104899826773301541734650485946166738970729377062140916731690459380808824006145052117788934480468248137646291300366422150499428755364945695293912201066422417196460114601503643109622351739766509691171720458690812566198386961108975827335021262297422226874142066575666967590622458844599803575763778921047479519462350246243730935248550639979898429602628782477234882601508753940346556255075155650540707795486093386349558303158500656019260441589595615110406797536668938470636451425978925079010838466388878331745286300239707322045423923872162285768103324094601987767300219587444534335456883382854315840327839087806562240531019794814583845294058053980466156334396459626574503359408146139215109096278434756734897022650306037898782442981684540525477112184608252414522309586083090103357611898180939198195804064445937860172357664557220033034689731294886999418621027105409051031027975731969779651069366365255297715639929540434600002840164575580159991191710405515168907040939091969072815339681171367223872256418093064117998631201153047104561639456200706292971694965231525674082998889200384813041372146580979285579470221213828732216995799098675603503296421339794579028705967380410089817961710688888065249694926534380998950114321775032296520270849271812574215865874913559687411967200289867305117132957669365661344551610139851615981991098901848461385052890888666982742994953691407773989566395612204387139006981733340747028309528286350304263344502829039626888668023956616391516277277233380177698535167403421646550142483811278839586007900141878094082469208819325097514360893291436954722061766557854013107306082976434686363417639893511583354280079215765922005121723668966272538020553239882034085204056389818493455810157001017101983315246976065589629883769125622629991707504687112492074561590945835898204793635748235995721923094920571746290757905920046934739352269146774807858075468300233206127810146488054706962106881365076932952508300947146178502801162207539255152238409051139090953854118526392079886464224709845670670296339553995278740405672843947174039393235970987569269941951394858885175333946218326532796335295774978924952616425228292966460231073420258386393648595008259447719875106075461707073655122386110969675346075456415352212708204784171456053517988321397213626791358536391864740220415282076689005150311677250036582119685161934859784790568181761725462960027278365093963700576748650835206974049500026297000705900429992956089156172625342727934923556872162427797419647200770077974640418961127613159656168820709145214926160426038882201746745185770610211043034666576291249093647904185663078484165170472182003006022857041260047448245078896421108353944733877623241665885889653804439636486174403144579182913043960481303263504764447357977569583589365009095597062993386169422446365496145637843678408476318551774884115403190697956470561617572178454077351435456197099102318472599290604180952499568213758983355350466460443769790139508616444855685382044652749470419436826307711434408193947337911834050882577635465415712784398966927488846093169625423240183878491122165992084978471722216094613028168186264311700007319813915226662039167187736450057752713699566504528886333250503272167226001283154422731933715147618276815421860187830173729682270542797155157490809081602803080445557592487298058170796125200264438054121828164643793729288899710313182699587454194288937627923969973982595754970399299082826345130260822068312706351638217899581647410749544928148760363151601083844638605832717159300608846145549201317360447162122343180609590156337117496410644133900099013637596681055917266539344127267201555863542256737300508472232810889704378764958167292096358167810274948782744579474945218007782665754795567213332118579227107840767049869450577941445912700596860669446822480331504065829472399113435696748662219628223464914268386726227015946509551775726662234414211227879409741865281495871818820061062513744723890842608327719008917826833648125997076378025986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [308304126367774272855413248,2218609806404935159401411449347,2466266734841771506305476989447,302259054529800367040696840,2535609513438380752900200043018,34536232493505190302220,3773381483992360453135567819279,2535609513438380695724521132562,24339961177118580650671964993720851,2436495720376259463441191571988,2466273982050450724810612576789,36749283289814641971736,309522645611292299977789978,308303240906033336071000603,1822452069906183584195434549788,114094805533,2535609513438380711117683921438,3733781919733707583244231184928,3763492480381408740881655829027,302266581756288516842918436,2535609513438380717717438042661,33650104160455031427623,29856974740725743986936139547644457,696982703330798953933988280747377105998382,2060145021258005580073207796271,4159629665732441675994727584309,309521759915355386745229879,301058836456188620449813050,70456386216624323759461067773664432706,23041728506159402222755218484400718,309521760131547963826410063,111946928720,372358007887384040822149714,2535602259293131199580342620755,115170382426,297423351269384840449135198,461828554846790351815905888,3367340786149004507199608328801,3050356800613450062417428124258,3050356800613450082208637424227,24339961177118580614623374885818980,30992789678531565930422283925426789,3783298311641415349487571767910,287752387290192786956325479,30992789678531565876414272769593960,30992789678531565930457468298039913,30830520495764186554687255288386155,116242420332,3773371812585659403319759999598,1938453072505124126963317885601132298506878,2436528362258832773967503987568,479948568225676996370371442,301058541254246842370397045,297423793991242607867564919,24989077512599129068293976579412856,479958604479581744309408634,400169500385016218778801019,70457359891139638563532955323616924542,30830520495764186410572067213316993,116242682754,3773381483992360453135567295363,3060338910847023991884305273732,23204007592447390939370031166296965,5397335743342004877772970875273588181532021639,2832560357779561272978568680330,2436499347596458190496471389067,1938453072505124126963317885607733932200845,696982703574227489305465605738508566008720,30830530399284500837764636974945170,308312981777792938081489811,30506011848043778176258150432543636,691536856232048346561039060810368970953628,30506011848043778176258149627237277,3783299521304960605267365434271,114097165216,29856974740725743986936139279012770,115168154531,2047375332365407694500056957029573159162788,253228318989209752806616308309103350698,4129908222390964493305439720364,4129879201086446822857483097006,1257898213499594034883698889649,195868859424670205243167666,3723878398533908723922275439540,3109858930269051490465220039607,28558900489821458297999871284515769,459410555597551108461859770,3763492480676610742045980365755,3060299007143878265344639767485,102283252670,3773352469772257303686535320511,3773352469772257303688145933248,1393934165665619890593454110176405125239745,2436495720376259463445486867394,115169989571,3773381488715303467134850044869,84567299014,30506011840789780536692826153063367,3367345621852282965716307153864,28883270503974387380156560709915595,3763492480381408725488492254157,111947453390,162184964378319173067663356096038966223,113021064144,3763492480381408776077034001361,301050571450086497807176658,36749337333016075899861,2812779912781391136855169569750,114094019543,110873252824,28558900526089675536221329599468505,2535602258997712979467032630234,249922448552422044946299815446302036958,24015571418791378817272311907095520,3723878399419406482655862363105,29856974723800044570495402229896162,372366714822651027402134499,5397335743342004957008384139956039195459458020,36749283289818937463783,23041728506159402222755220095013864,421298585929104971707521304338490595495107698935622241739890660331,307091952930283194124866540,34831632655246777521134,3050424501049698372594478257136,51428123564037292489865956120941606902384575329865880126788595,696981373615926283982748220930853237167093,111949288438,3624823851101936661010415195127,3733767407458171298338078069752,18824344290380910050531342291866619,285340734711801393967174653,2352281625406566027049036249020331995173887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1788997308077249929247549428295166659879098507678476592582458152568035077987258969485733348916114417903523385414219749831519801753443132221600816069469856006980830771731953170958052349581369736546615985954533778227441428963426076494541339822074585671609087740629317231648626329491818256474042046035261992773401489341068539503667991956326753809639937862841106876797490439800923124207130124279457066905505445479660724732249596477539052034487388776453366557511024922694511485509308492484000614643279481412997974676760992513177666934547097301095326571157482826629596164846737589709094549176998003949119741252809644827440509869376172953467369033819142155454547092088474416053478709520623986586606429141476951594524067717937205766035965084125803447198925632611538363875646104754698864974232569428978830281397788048027551897141599389663653781459390827864087781811699324279856849614322707050200023219149563183316389813614644576851873769883747430766644532394811320771290505808199619981610015965946057351481917506561541808632613775594041306616180365855378266184342423916266565553334753635314367532409963509298262854905171334003178450201206103232175573140815656130571297577031081405426601351217299210780929860421672285276847923648973732626350059245502581569727423281935975858331724730972663579848488290562566014872432556751640751728909569398275258252869634574103165866898359897202950482001521903573865617567762508857106724855887902694382353651308706058269205215638088140999839524326634745536485222688762682473055043809734632461244573261212747398682242779942013922347175371187820703033182074836144831941150457219823123197705883180079655149841355283131340161870570437369558198583940175304214543547710964667095716196891513100566428123921588787154148503420775387966161546628458068583026940207694466380199077539853397690641265517701691481827418592308254040304341471104154815914555151721643093952631213521273343288578888710339986679871006602061857304311020074337661420958779860795262813436820135947058940499222044586657396662254370685534014457018466929902051589542487355955119835206751338919443528822546322613907855643212154798048184773709116626668170640913764076778237514913478613035091317870833224463484640373794268007472370389812036151938556372026243142163383993988667678027876375722494621734510247038550576325726821735769428231516767264988613598253875175115853607971073945550742969263990512170865718938366241939620932364987547292045593827643600035184465625708753553047708648969260990460004283659744140100023790097076159085935444163221767147390751324878050407251592039450569990956616973404481301160736780574837277971394548662388830672438894758679329445376348103646928110521725778486748322219483855669808719829277761078829562135746485120751971499950644765000289173907234011474694029546435257031619239959180765424105014626731934534139037507028681346709478883268737133951828943652787314128133535200104971225803271429723101404693930388428911343651341736346403572847522897997802419409846673948637434280176494883340109312597445781067082270372843843498522234910313157139778328975627817831122685409400252341404121660529569001174849524919941384238942582295163144480591260714131946221873995368401715805910991761183599241588662717530079582331303226894891871961017554162313508025598510570460393634129049580255267043254794793715295103654106124717808666369753482634)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [189424401348636873194902144500269454342,680645824944624516937202231289189549872143,23204334447303388507430738125689873,84416120135595684984141948115236295702,489630011036498777707058200,3723878399124258614864468775963,32470161148251430589469,2228553225847625515833628431391,454574999821002989960434723,29856974723800339718409370964759588,275668146031837441188992038,3783299521304906568672933286951,696981374102783361978372380764608531010601,2228553227175809090343743525930,32470107067659619963947,116241962029,29938104371886057809117016161915956,3763492480381354750475570648119,114096772152,84416120135592052156078966266611766331,2436495720376259463439580763196,23909826915584906826814,5664944684394251874196858634077866552776070207,33649779844097590301761,35420667275173707650115,36601258895891119215685,34684040540910610682951,33059484033738884518985,3773371812585659403318149387338,23909772878986988360780,32321614270791040504910,3763491271455481050852513190992,23042055367062242498177918073967697,290165220496161112115811411,696982703574217583366414077520770772669524,2436488466673677744489534002261,34240472037204135482455,3773395996563116707419159270488,3763492480676610709047746139225,301058836672403184003355738,37486702611429177889884,470287197922664710911759454,459410703171527897864082528,680637185043761743939122031412482794525793,30506011840789780536690616122512485,3773396000105323967916474635377,766338759169392657873704783491864040751948026103633010,28558900523671824005096054224491635,6277862078334847772246122850213688958406696526782186034293,6277862078700446189030833885996025523768493765311228974198,6277862084547166471115746995911988787994865541097180271735,6277820169044021992850682852711089586430218196084212536440,6277862084181568032528373434729204081241636096941592319097,6277820180006622480879902698677680439974896522043720111226,766338759927525437819943475042016424128770876353451131,766340952179981434174320780569265498553300360252265596,766331816322898932928060880197703615789635651279164541,6277772283674250161570828415817566869977968866286745588862,6277823170969500184008453564527028587385085030170801640575,6277847116212326213521865413699327810966079072969585759360,6277862078700446210822862587430194340537878755890353837185,6277772278558369933823859154366491139268230110486644298882,766331816456774182851564174247318307343871628103029891,6277847114750155439497472673085515961105728373098204796036,6277847108903212237096121759764134146969996726282275427461,51428123596964925315584276607311122874087469256415792244102278,51428123608937181843806094955179877152438637319892730211898503,6277847119135150967884549101395778306890653424561591587976,6277823170968831047314963742106981124965259702947714339979,6277847115115664762194405619356151913776329528643201438861,3763492480381408751883483223183,3644650234838908650420291540113,30108185147923100734610,32173968282603196322963,33945143970446965806228,34535439789602838221973,29517817253581004346518,25385530408289024742551,30108185147923906335896,36750039967126250624153,36750112020318482076826,406215605132538870822868123,340925640961069163683058844,360275538129070279925765277,442483380261475680100226206,319167042423477278177629343,355439244482743809409619104,51428123617915551242121279542699698677675799581113208150594722,253902021312832249476519075,379621450313938522672108708,308303240906033340366492837,279289906697023172663088294,1257898213499540007081870234791,1257898213499503969488221246632,3763491271455336935668464653481,3763492480381408787059264885930,3763491271455481050856539722923,3723878398533908730530352501932,30911660032861337989466484223644845,35049271596843900279592537636476078,10385831787687244639828752843969717,493256788495342665231176886,493257378863210619048629431,4090296556919147956344774661305,4090301392622498481251604567227,115167761596,115168220349,4248752881947676631531862561983,4248757717651027156438692467905,113023030466,4169524719433412293938318611654,475112864947218479671547080,475123491568991181428036810,106579530955,484794307758040261008233677,109799380174,109798790351,109799183568,766333278002964003490707009076483734264788410885903569,766333278002964003490707009076483734228746419727406290,766333278002964003490707009076483734228715633401828563,766333278002964003490707009076484767300470937130276052,766333278002964003490707009076483734228698019739833557,766333278002964003490707009076483734228733225587872982,766333278002964003490707009076483734228737623634384087,766333278002964003490707009076485947892091654541579480,766333278002964003490707009076483734228698019739702489,766333278002964003490707009076483734228720031448339674,6277862082353977220460927167923668093941335634004577522909,6277802213400281116595871818354583765464391365669028271327,766333278002964003490707009076483734228698019740390624,30255578934535570724065,34682797512225863111906,93544713905962594820539498669468466264236753327333,93544713905962594820381039926145414372435701437672,93544713905962594820539496251173943047622789338347,37783417951811477476589,36602663928806581245167,51428148119888562336933666786243381415319044107883576703751411,454574852247070182097589493,295011403236843491831715062,276876482852898319552910583,19797969280834683930549271726265593,6277790234201620095676334052450624882487795395379273831674,51427755768098083338641284961088776883428747330591727054918907,6277679483434152564898689947356093913684827260135398610175,24795342688717003560197,166173459780896683451945461498086233350,285340734711818984811042055,291385954105665107338073352,766331816322898932928060880197705239157199114690008332,6277736354847455247088793138757649328363103732299094988046,2060145022143449308805405611279,3819512132756706577,2416735833167861145145346495762,28272923431338065377727199467610729568871042338555020089819143938174784790,2416739461273719756116578145559,3733781919733761615448401384728,34240472021809630516506,766333277378483245576653185454157632725800701977335067,308312981777792936201655580,34240327906621554660638,3451258262443348096540383214489207392391019088753373963229909330957599,2069045076716252909509806177812802912785698,85080734133505068915752721102109676837,37192960029468036306215,167502525477800362327216208234809529642,421296175056100065825070868361908545894840153828987469810797810988,696981374102832883205835612903788915725616,696982703330828670541330989334585740629297,2416739461273719753907621893428,5709671412662073875523515135925491547635225909,27156778182317086840119,229723062631075843718976824,2436525944407211570107343934777,3733781919438559667073521161530,34978161647371867460923,2416739461273719729718365951292,3451284599154807880784124806619887301352477404456551593104736788059454,6277847115116021595895653592266478146924666778060462658880,282914765478284221047969089,411048357058066173695497539,19797929666752836502499743209002310,10385831803403871311258012858881366,3763492480381300689674970961239,277154422952952319775224271699651990874,6277844124883805394116884615292188011172262907846713415011,625367261009063525255533205211560501327004936663739599424392992106,26566121987203516503440,2535592580064181918812093322641,309522645611320888086336978,20771643794930082846628774470751701,3451281306337495547873332508682942591010343276407252378859482551588310,20771544742801978613787112286197212,6228696484018046426814141396070220078546278527130940872169,2069153403604909313644324564816465576990186,1393961418490713840491294920842734812796399,15543189207885849155939833380522441557487618540017153761836426601242357013556444665343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36255740535611157052346911767191566083834196852828867099513931863509511822754106919928543700538967945975132771339620950953839993313064093716643116091505817913099244826588028633032128381976291108079707178035462349004558866804510147333891813093097228367004437751644640194567172581056993904037331227338430072809614214177666951274028200092729924234528187138703471175989842705069753278074066270535347143289314311012508197874643926447077465576346872260316381302237808208549309157544723405463956768393300138874933330656806623953124273437057477204565174358438092714433250755386472665146020027325399174933224094475756625620551433622922925695415944137136631623815296706906511251130270045821549762942999300221699971036408703978394561545519924133870808964802029396565325265193595517160055580712373238036453244067365990785792632749941655564576387755295846577824185922466102856851936767235525911392075006985869959696222926692614697767587198593178702197557930275697444357244253382859156583039453110291163784766652136442732067468844020536072115724310325643583619133168604355388947753052482996196568258368724673611525778382998192650372833334961051682021746646946965060936964285797795687378556348470955702186771581941706306844797939670134544926618861749945174442392613942577541351538792083966894971628360365197247352416780509823043650559846582967692978791178856302071054539546043146271178729653281690488867227908626169318632287853057321486537385202351887677896485749637909172079059151819798992220356601807709438290886191181593355517054580554479622571163327201527480901827556164028414756184564044125182959459892925002254403038916518124586891017315024830365362982782356735398250556799535644674889634981074491169679207775547451305685636608655755471450233036100781275332556311170703883307569693259374696753288477078528544316925801926078786812228205025461149491121966023082584030382799817230984968331430914808556525049252932137265251731669349846034187804450632705096089984077966767818048846505549970862316949257293271478329676518238921069385958638296888251084079149537219598534148112636188106072244052405398806443536779679860337624958090234552904636177961886387521224163956708617753546563164946525442024924527238299596733900405404163764936461431160583874612933235897986348739635642246967807953242762879380000118258106600942007872850209867107439866563740573200065708685017976480787876888778517472725809445040767032667665692988049017264365318648823480444235777886859727423299459612952197206482115303155735045995232200917544150376732852642344990125622610871435250388462066492478938468693849890271397650607871905156024210846728897717930369901054427910316008303040546518152014390233012415302236131216136126147344324620122734929007747085724231690072964579268864446611725560410629741582944054036471703382987193778564000989921430030016933115031358970061541864450059223923447124792283906396288865689135021606257810728711514258589394017992854404070454320000152373426563791410047347621869151324940855071515989573228970861611922953142204475263652936783595264193746703010883865137025729119948323690764715930002484540692522035986700957597552856299852192469436439908431605221429337968979526266402518323994387380820678860132330805625777862182168406493794240473689251320947394806483621331102319868420716242589747856506438696684544929426773968275315342804394594789421101183989632967926490465905545790818801764910230597633794703387984421733289717582566354356845897554956129463582200517457435785948719056318496141989013645409978653550237186719452640105521336188529289539677582074492740056028705227905530380679273644438791887463548280291506782033299493086824300)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [279811905220486822755186768686405522951,253227345304788505297110627480798631432,421298987590026311996256409751335765504192294483307175152937506347,3763492480676610673863373526572,28883300214535773545715035251447341,28883389355890008650011861386040878,102285612591,309522645467100146088777269,277153449228916991009379161167478527543,16770857370669050256152377948602193532389824058,2387020430027524740010880538180,5575763480342384365521542506042605297056486982,1248192556024252897748193200871352530198125431272707676,84416120135595684984069883924128601695,271401735183732305894224431904954941320104173209868034749750023838707507992171,24339961177118137820708011818653297,10304702164988674459872449950357106,10304702164988673919436088834692723,1393956765381442145305264538322552485975669,3842681951956134581177951196790,1248192556024252897750059400435963356154521565572306558,460609592719251970575701631,1725645590887794940182809703548833339546017397256683195681569702614670,60266454339195934726993339352387581043102645393206057592854196,5709682307679990462751960078178052320597382838,127330048876499024478992253835171478115698866831212808312270393036776496174540295584356218,112910502407138555913046964900873115033903807207291,3763492480381300674281539540862,29856974723800044570495395517994879,24989077562165678022353925388539776,2357271185524753552494847104897,4159633292952730481638818846607,244588337076039802588686110220977739664,2535534550296548722721964988305,2535573237251068084749593253778,8544958609522822814610659191689458576109615328241150494411561512025474208512425704235796810373042,127329805968771509028985961089050829834586247161621068340500372992728931813989459231152127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 113234132803664929458759155412699855502322719960494420073462055365817428646179452803946728640351892854747204338490472745344935044780257105547121957081659646314411505918831152890995367935654738163916403278675144169300684048929502342327541068471600771300798085880977974851154248098050429414705898606960908187664313370308475433560977114368221496107838833642753362411783892183205068684395382984012909406837376158464685114196954674719029151612834386737853917514198189177343265147018840822415790059956600698945779582932300106877247749030104977792581611994251795808576720953493005803245502227039979264106643027016621417848275413548665343103687221217548587686213819242247208971352658478632762661498135662255451851496249345983006728750102141625813023982123467035726243960598302039036149813707851859858749180349071750392885201931454686384384214922031179030351596719148104286182493724386385238012393159980682056074035648784409948571844523308831457016809435717398913873150040707500129562674878990750281865334991865336643646823766668185598603779677042183864224583524437085326823440684106146936725274392113757967386149549925844631833578270283007888697528476153470333813927493753845868840488947335523759039503895712855552399853856893583923217370016446644947107066784481771671551819558310571050846556448045258618494779493587134632467331886648156807879054817181845635407931283081025772762317432128858086934235979882523730116851476326383912831483759343957116075869059788838965898808017919353561066601205698877870630867562869118546349216737383381827592135258399551596775431240519930020904943752287194073122925913789031287241032203819832074129087885994681701621712456161691647205646583366031054895609083996959301995281993528584739041119670381474279407210734767983341675005568477704576404684774414673679530194981718596775911563050174183137324009561524117789603411479423476253592050147778652549620328890475485156297535694699664120067178000184182922397693037140510232020164744099240279435483649163220763161186371594072996076651911892395635936768478264056355772464625072420680768223449322739611988036853399822091204053823638083580650907901759496168780256116654759363546633634934757756857125932181490371778151430892339856118890153762407276805574299749295233988153388494465171001564375784968468799667893253849445512824937065741526082969184707685412745956616185184967603917281781938548861186809699141044988802690025402656588692500374505374806898431586121399336687481746606132011241105129510368955288154895946657589796173718131542609696542178742256422503928420869952855424951857343906676790025081543748207293872581971718016803547504159599330301633215018269244463735471013396796642404976802151377298219769235019446939118470783452324880912859788396413131288757639812418941945303258654508858222218100318075292862200913711136513010564052945682671838407247129640809726905712516226159472325469807386816169966157409452353914933092)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [164843825948712902804893973393164376102,299846662153940440689711150,299849025048558531348535343,392916535835196397548017712,51426750328292577811682735155965531433398884151522328755738680,766318296317645576770346558904699915472530018573654075,36601637270827585771581,231612009659327713014121861915867117414918925771587393782052732838389333366846,163513705180270131314024230653755332671,23041728506159402222755218484009024,17769470778161000238398614088030274,3921925832277013384419533461572,32173968282603196487749,5174273840196140618334971227265175119138003014,82955900999,34535493832798366832712,36306615475246240864330,33649887725956128479308,299847992103104139846981709,2535573237251068082550569998414,2535534551181992440460926031951,95841589328,3060328028448395935792596392017,2357271184491735884367112214610,2228553227175809090344280791123,37783526057994817869908,2535591377779136125314677610582,19148892559436573398894741836929111,317309547632615659758158690172641915485339541842368604,3050424501049698372588841572446,1248192556024252897748193200871352530288197423820118111,2535588958451757370159563675744,2535588957861461559800857892961,317311739751245410837715791247498266083292263993186406,357857391305911442713319528,2535588952401153170626883098729,3763492480381246525530747345005,2047343430893508856516154993875841633622133,4549874753373461475668332866597104210155804793,285340734711847585267718266,3451269787805790509751582414222851941583221153521210309517965671176322,4040787420632753455921579235460,1125473186273193690495435806302118689965776031868655752,2287986436843855914930518726793,3114336275600151880454695419760004015433566765355146352785,309518217924197287228905619,2069121502376488532258625379062502541662358,6277799224264503380470648974730997068667982640492997679257,11419266602074200938909577917991763968499259547,6277790243337075824657691510262134816494196556618385496220,231610242596570197457780576659306291155942930342324513726246229135289149200544,295011108088942715088804003,421297581519261536835355977577658593613132311142141363929572874410,2297837972314715717163786213547,85080896432399607344587011642351163565,421297581519261531353342169605062716190814094586943374868256037040,22068053988433535958433386604140721,45677323562231731524274072920384882694458347559090,309520135791156390482876595,6277742343715968036649510354205074937095411379260605503668,2228535091960079097015898347702,233954512971094265063300721253526018231,37045314008291889780921,156867727846910454503139608633998448826,19960198792695831695346796050290875,696982703006230876627884922818824138954940,6277790239316875826334494266262557000137364184587834923197,295012731672674566862411966,29856974723800044570495395249559743,28272802098412620572392076060901804231427500311526487655090769161820215495,766331815698439953085489996633411950008793121963808969,10385831803405641748329126239181003,3138931044100527113658425496867835318437169976910536710372,696981374102783328122250460749541778823404,696982703330828668119199543293463973828854,555397985947615237637306809780706843171063,210649694735849424958978089378917738646354440598087527414064355582,696981374102783328121069797064632454519040,421298183924799855209369078039609159340063740384982274545636776195,2297893588806168727225953851652,309522645467177112707242245,309522645467177110828194054,276876482852898336196401415,51428074545133533755835643792041788377083241988041144276523273,85080734133499023252970383310096472335,20122596786517113258000764537805076,51427363338482276509481795794017269727632468448046044597328150,1361255759516408360197053730528824851634456,421292960738577997710413663938267391961092281356053321517129701657,6277679483434152564890714335992471593512052272004173568284,194660524026999681231362338,36455018197933184129316,256315593253331624262572326,285340734711792596531976487,696978714185903634628921937929201616296232,51427927407601217946085968112793825630847337807796670637185321,93547122446337720876817915319085814685713143601451,34831632655242214119725,2436495720228595419067758450990,277154422952952319775224271699652516144,421298786673733908527805593944406330434593191787069313301284821299,29518339723916216670519,5709671415985387253905879618565596069355460920,20447154954256206821151155791468859,24339961177119318538449313496078652,914746799889189085788320324952080806713661,85080409585228759254296400410623383874,34978918342278345529668,421296576962175796784889182154789384204553687761119156613955361095,3451292826677520933017242353178752167940147512656609680197144534227275,27156489916752268073293,51428148098929165973128981090197248221792763880828863235135823,168822178809387606603971444087015479633,31879811277092125317462,696981373615926269470915442552304879704410,10142403264407387126731452154550619,4130035162553881429700299626845,696982703574168047623575859793126546119007,295009779833293012843764064,766329623847419151034765138208851116657487817678952802,3763492480381156550297638574435,37192905966481298561381,10385811996363685016678019982039399,2812787161613437932002821413224,210376412107980105617119594,270825064307981805053516140,85080734113695610434880810926968805743,85080734133492979066594167933251492213,3451291176753369011727197473000349643096823891059907336702656555424119,421295371660562887926765638748285594046714161472117797530939857293,93547434880017000978158351724008202785597918189986,231610463506364953335232432748532934163893289948417342599386914829318325967326,573444107252325667177660908960040986906318420063130257307878571199503987228053204459320339616684345039359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2901580917503973423636690257311052826672744555818840170352927947072667561467081481479726303064598448915237218154661284406489947757609334215440888853325917984663671213014291335367700553041162468918086937838120713730702687398572278849094011978631763883514507723662759643720302165232161622436253487969113443562088295155785226564159518983333304961038385490902604171309362127113482440289111299216279015211252745509521083243369650779660239681253571410144461003898677988583444211614824394626273205065192995390713558515046830203630400617208311039371182799026143416932271828067208925806893948898353900312650575246713755586222813542523910790581323934674574230750268007841475674121577570009616324766317105378775519181087161924267472276428336792342777500581458331975698155139595862627383171649696578234715834083593510468580046201336795437736906512959177904725362327940755236489812245121723638888984065103686346400007300963879124241039672789018347875619266339710590313215896555363455516364519420279595691956135438915871531046063244326191014411323030678293292208552797782796247665112166201331776861928395235896848025698418069514587309180915457086304994634308220848698017993694595178685346573812905723383039715638720439290290491374886424761050513408837303027824691450769692550622671357156764997142568059078511499457745745603756434979525566349758201576951015230431928445858586317620048844420823385093464197376822492158274686543967030091664930491166631692513517144726386719280196775772977008959662121045344466790218644778116039776214831608401868746948186449535679941803769114718711537857378289933964672005438891875370900323347409140266730028279287688908792132360475935891832953712020251440183080173916027896301230935998577794427308386544703410887076258606796396172804128146731575149508225373213447124226469409457342588225060535043209445716432983920187528722590692999234303070044402613146793593753843483857647493839718367489170602039788510793456904177072412552291268808659431997084488829566727243559541600499632129406444576427944772977753758341517503023559755947144776818427086558487635481199919436657864557673325208374687589847137885125674739232258035590784559003634106339761147430082742099993155906296789800406114298130173868792391372695649057037658226063690026064114846111675968189604488900390417886928991881945512480550470264372593969855106529035714925424242893507035555462010808415496863045708146647502559459918983598230714651405354555520759121932145343533121751774461293493121793026758993400607782216078388059518196315374839098402738741547480861954871432925774743174136724263019621036960417472651851097679929422016745686077242741379154878240857649305866231950607840071169378973807952391366837998223193696095460787494843254621940428719775212297558941479982092575754361627608660588267694857389212564234739925011965662560825437767400410479603679776204162043868954353144813234147622034754615607610210353343426035622390088243631303974277747567525820560108738233736903544706847394455752827403397743095666870174826992346215223761073928505913458064542057453872774978681459836432052232624087393424946405635636625948235546843787458295158278200369261530640050697479307860112169121364672468090002638803183690367613446638518536193243543324005757245477262043093352161179586738520738317706576146746944697870758994199053309)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421300192769030600311836789973856614216522501878280437172991859220,3451264848679789747544401307674478479401514911784862834585047924120169,2416720116099134423836301367914,285340734711810198651148907,28272802101705035855914894690890752379307359543924144214354265385391790711,85080734133484510092530887390011890298,85080734113695610434880810926969330301,231610463344552616382976241422276994247846535557805168274887872257244267977383,285340291485461300493064872,2268172147088005049414071229100,259947093583189105867266734,447628667837558648541380224239076866908262825812005505196322888370,28272802088532361148975374150721336523990773513520790022206889121111513782,374188634621758782520170665676352420370431779253983947,3451269782983921900306416188416776475195899169520324406426213977332428,2436561009897618968197820127950,276876482852898333780482767,2535592586705766442870347635408,51427657673408555655122758636265291686821764612124064324426449,1306825200775003956169622463813857320540883,8544930113401492697735477968101153625364402912635865182778197753966516596342892764357437672397544,18600128283553685626579208900692958597357148929,1897351107351089571016978726909087779180813249638248118013679853396284380882049801,15543218849756068211717690364299627891647769860809292548257882894789420263092625251124,25513206805896060534688887911347255536865342960923317798837051,15543137330317208979924869581481168844907643580655291989771287230604683359968856283968,51427927416582144570749619708707041223709018230424481425136451,10170054593222417138156912990026164420897282885,45802001201938159025624317244328071412798051562344804548254548,12750427562143735011305081345769152849252966512237651729758622690497444317221476898313817501211492,362693684952231313743911782,28272802080304838362351374410557146696560312714375621883542562290218736514,309518217906306064357268356,20771574469083680060920092544736133,6277796226358333152378298687657483894240321241080401402767,421297581519261537931705381810533699573266837873663177747403807635,231610794817147900444740341822145187054384939662075371319734932595525271952350,275668145689535280325762015,421300192474764516606039013106753920219990893688217098078211447778,12550423221844099038667364447738660439156498110925184091533972553516668813640863619458376308005862,30992789678531565876414268742540263,51427534977983218953668038143917995598359122163217079989607401,12668184528524910303228823039362458004822039530,290175256083412164899937260,29856974740725743986936139279145965,6277814176886684455389474611186098476307801805699870530546,57423921697017694458654166498468763881010104656363190760729369417773410499338983728669484270438257328979310975999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 823045875031770213031668059384617120735630365701982953065350344294660382948438193764898240873533345507829613206088318813870035772353695531714028051220342900679824127555311669323325316415518833933001482617632128064289690336916797404848450597505170164420950051671531773146864862252721103177973179161192614654465198197376925895009509952018850120851526585538940860954782265636523910198856591193873202005310146661372067878705638719802510377809867923834829211256742168003008856708698276016878283448670806923146011634124702891783951623306035028784420844188346569982674100215302804708639430042775438127683225030651967535830894817428130118570364311449346270595288541261535789202628672716371772821372127082605350413144524329113729106757770947752220960871651660804369750408435394795920207991373938441136325689492811437968338212173093187550738682465769466954205509695472899247269945289452135797794088851417704646867655122823530638504089152421646510339015382715995129050035124181237449659885319919108753361516839636603325764562082734328798486275332831912225094568130172278609327180837301322630128136689481404857968045814112982622761104974341072767142080350096831422504804499875980413651585970480951372328057098309233850183933333011795328319765026625228972790714715848540621536635446077270608678079170869573398460587401916589680579873884023559840372716290005028403610347645076117058364167395558650022152196268394655347581004428408860233142392995790137838343418940754173447203800926954547334455774647709966616626354983888832215568353961314014003141131323027659955725900744358713023648760979208282504506047105462172629412363521159704232933444189481781776718923592133467346569503693623205125368702877235124306501860102119571258374183828161589857720660260578184475054055762217851635848692083148484064276839189831869710256831176692147996758442100437973560169282113664090641632759770020017277027578671723405754866917889060634406634288507005131581272968033450544334893506724648592585937969369581955151924742785898602090708085216694496727076673534634925911547279317275243227666635976141538889659794752785869812421280519551161892953463409432066099321660810940248044139897799983384975056281371510011574300378949377121771010087679105604828063309801974517548077089707940965923277692105996596566058704830170349304237763139969577565408808188840559905817638401535436295806701213657054260031010755239625933006474964088051456642731495800796068416863745737129488747123869353402346374201311303499596271545267816371368585723247756556035624372761399262880423239546016418533579998135606157386568444884978111085082134973354087283903767767188768880854336665117122604052603755645357789640116056340221565126889009458233598072848316416472748719677295578141980515977930115787195497909243412727224308948469567618541960749963673346840875747869979146702336303674905484944496985676001906864819316821210453083571904812947789751275441)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [855685304578954543356449331988940123586147611392768980285042071560143101387201140017028930668915846454275,3783299521304960611864435203076,1306833176630053639239515058590466443189257,696981373615975814883241521621729718869003,24339961226686310250395827815455756,2357324384901914691888170343437,421296977813957456641363736940185539439344043830826338364444548255,127330048802351374903966784677385508773973974343546234420385607065837926886369272483552766,170156843303152246869504389692668517887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9690884389898805045745376372031659344512620701054407149255664211061762917364295805757098381797780159683532363684591186211219870840933968125457477110889385609342614541621022346142344511369174665089828516278041370093156861292925575292014660175184205871784430946367956006755894605453026262025085161417901332855875006129575713850478780919012221443972124954199224603664447888939938882396770181916797316988389754693702937667675622614199452770951112362149785884341291132162397189678399754683903783627345473574766900256498152672549332024285232283411974503158875352974875983018608428628660346776859521729609533975635553093637978639876533913192123481476529480284944524768952370557649351343167313804952375743028009568260087695557750966014655886438801741705085992175018524846830731209877941270251209484295043683870382660800434517003725420536203833348783276464959970998263980121437340333392541032184173237032784338652940581601837172807109544145565780294377143498791845432783207498455310924583480709312024775747676187851117490447315170598440719191926912075942282801464593952766997579192923735999974920802835031240202767054398116029065604710342940429696551158684749046434146472592540047236578612617086740199069191693851839430324279744996609474121722675032438805027082264759048578231716570104840077968776997100906498912433533075763726251554916999420873587983492560960880411609046104214813869111134415371006778093895684502331208703341243840176924871517779402624715986052716314454138037277042102096495373306248621067723267841918094025258817033690275560736785539389361192562740744938918124564326609549195426527148714470937587612836256159767624240404218076653331628150144942818578992927087705242603938897967688194841109588481992537685921298712165598547716407253839075481360681628672171508531070639259809060952590767523768603782752232308211779924237317106307514931703089001691673965436198694938505452677645929854121711667015001323885027612383582480126197665878778451801229570202616592323867852460919710582625130658629355424023581805618132786108679756960824767992513676677284960099909180354980871873537956292086257777659031851431862989711777666414836325611214727068702900789040962865268323588012535011916643279296309982471050805840968671637356254663130321677612842478595336489757188620493858361243815260970800798719657714634290507949386937882884282156978695570346150858731466095900246535686793068573636448696026058779218910412119690461585947060993427220627705435280689707990738556769646957324267930192696045460854428322177857396897494094405538787732650788212996114575342732678083414346744959784396004431390373489743477145034749611171999967405202839969402595172966140838989656566154740384194363946920732669612774753349108145651061223383430043033073662492826190073601547726609659358088925431718024617919669)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272950381403066911537976730303192728707157966994113479247306826185449217,35421856179289668886275,2228552018249989541686609059589,51427927431542441374916764214700409374038528074473241084075783,9367738265731277411833979673708073549715410738048250158857,766334738389482402710862146408895630502818831377276682,421295773125354737481938085167740900761884072863468465351420190477,2287990063768852693607158783759,1238086335986491268133580742416,35421784130496021438226,29856964820279730287453196325003028,301058541308287839143501593,28883300220580402643788181124980506,2535573241236033231802486791963,229723062631075845329592092,6277679483434152564902677631343448661303538681317850259232,31288488368915943694114,2535602259293131190786664996644,309522645232919560387010342,3892234614885201898028365324072,6277847120231990819729079269998977012578512708329274777387,85080734143402544010713867017989529392,461828407020607583086944049,3763492480676610735434146160434,3050356800613450082206221508403,3050424501049698372593137065781,4050661917871631396599383662391,24989077562165678022353925388410680,309521760167550372834746171,3423140386208718653,24989127097901136785827552086335294,4467966688095805248,1238086335987229873867779776322,270822702530190434909462339,309521759915285021760069445,23041728536384761700718761183354694,3763488853161210035830299434824,2416735832577565334785567104841,85080571794990405781694210867874373454,766331816813607884099537084573551455681121045364252495,421297380529373433925429958330531399357146918494521328908753084243,6277847119135507894145259495091829762144826299173498691413,309521759573011450078994262,17525824341162468728607610947968857,309521759789204022328336219,261155133526676654541414237,222466703393909317098970975,2386999880797222384549306310497,233349840089919731243097954,6277862084547166471091155953451602307226390542976065904483,24340010752750362402902629859860325,766338759883081838441133544205991993401322493791608682,67798741600669224645452894423341997932,24339485792427016597706669793255278,3525804365175551058874964516721,10142413177601617588666006243123061,6277847120961492796663413014194972983437628262905267265402,80808419195,2822654423304230979103673425788,309521760167585557207359357,51428123617914088848432361297602244575637632566462177391058816,4288337944261762636880856686465,36602664199304428953476,290175846811662643952754567,275659882106665202764095369,2386991415807583766335438626699,309513494747086293048270732,301058836456188616423284621,85080896432393560500852723380489985934,309522645683402684265078672,37634781048553328582545,631635859755516942799583184777927449517972,3050435381382074904257051631509,308309291618259886177230745,3783433712218764044866279120794,696981374102783336583550101968689448755099,6277862078700446189030833885996025523473327845733366669212,6277679483434152564890714092593650410493067245051880841118,766318296317645576768885997628641956215523217903591327,44214974365898902536844484252674918008472383725473,2387032521352242679496432885667,2416735833167915194939288625060,166171187616183823482857874237071892389,297423351251352848142475174,3451292824065829727396226013824646313310513946609034727400641805066159,309521760131583148199026610,3050406367162404153156858978227,421299188653489171395685159863590759553735684405166136546332942261,20771713134087214659384079620972473,3050387024349290319090063155131,11151712112846314364934975364545932863846326206,37635789863667294773186,36306507388855183974340,766338759883163538110991006640742896120606534229467079,23041778062448813709110373809430472,2436557382677474330519436206025,280502669745678484110876618,3819512132757790667,479958309151519384916860876,421296174957990419656121439089362101373167704244764089416880136142,297423794045288006176939983,2476149696628070683185024573393,2228552017806835285576793923540,2099763938661282206735015780310,421299188653489168836407017610418432260051762650571103336547131353,6277847120231277195882726290048527424318030313753444523995,2476144861367676229619079421916,2416744297419774144188357189597,362686601186334227162308575,6277847116211657076828375591279280348546253745746498461665,6277847121327760235804079968671555620347604952279489617890,766338759124660496389127606361155490579618200309637092,35049241881443712377145271124762597,615300976753017211059428764651775691268071,493671858133208324219337674613453370904007656660679965088390717420,2228552016921805903403476590574,256318840042486368486105071,36159653829664943251441,296215310875440560202358772,295010370201167567222087669,51427363338482276509481795794017269727633501501758383989366775,74445774203715786664649797383481401337,51428123608937181308588210190444921755581398776332054068371452,309521760131528181208063997,85080896432400817008186323824430292991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8458614876170504090811459472196321758983310984424126024443086945559692010449925032487812101240895152372978793086586930404301034524879370593224729830268938353094279219125900261583762394239398648841328627408567521212285099418066742273718777391222884348098279333520931671446481537501359300538487203131915036910208499654916517752464194234245830618894133222491954930333814774464743446020212258769232312360016567517567635543208271867475167054482003850554340701679851124880174494148694919716581964526471671849693132438367476444486266503017788694309025246918007375091927765841022621207781111388752652655454061751614261777995707857617710461634398646513530179803192571495751724024652213155245574586369685872917405122672880628853257079969445505581794272296340335613992482178817424934831023639763665489418170450663682857319153642695359410330822117010946766932211816698157275100530031009355136264611963841091614604239102868266300788693606704286577228222461494014456182105726273021055478739232830023925519776320177550796635627389583098197190879757915283584967851925528449482479718536056484286941575439267126681032642535812563163615973187677777946355464159621739898530788046290892434388090019510141089838514737452283792522505509365891872461444609188566335215832578464245389449527109280989109965781263818628694471672080716846752210956333763429954138980766735757675860079379446765348149646435923567728907219809242884454900738214824411844678797139862909105565506462393084395794035711734437046791158388587575623812745054588615403435816217134192291846536938418765342121946542882847609962323478068305569277535108889743806959498019549462034069242012931524629770794905205814836357720708920532697096573910362528881714706444433510847945275166132495395930790430704680589751906469307941617627867930727521481877560909028700502260583372011082495019049314159211944280635578427209304333271521611989686475613668670149671103106775775706061180913872622736494549395671269652224573747888896081179611202541142546045764341745552716927644469165713513894306588457592593977543375586287819096622362972378653749353439935443283282046222520916456430838517835541456517175515618398220655677692468489551795059944616123633672152668679326574043478440176919241518612913158870766194180199670072700870345102055454347167450848819740882111899782060039944204519515387061638782970407610825394407017000694338075911668114609690981311118320725340267110567445628398737458640942667949594021384916222863091280595060376966488488849186851016688239642432258030835218083061226534863227136109928699026213721816082397235311764349363233805572396454716006257391517088583345183568922620708289014989815122461014703482073537538933158892756419805463915600526438890646075956707320794843405428567715672227350931734675882927596687384245867153281709903123613365808590644588050749845516887095825423528019949486199472794187172025826162977649261759439025747809405220450359996794909814564013565013833318758957368065973619012550955379147964133927288800430538382256574197524320276639299479629222225839918530108953890362275162677504772131478993883868112602915334606823878278885187020550896085748092556049388465163286455689088897201536188404214815090867881566348769471209800688557511311085228420768834608311110384520424938162546541789)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [357850307612056555664678915,67797524626382444011397843746247811077,28272802098411816833569907409552284418499007770855296242521960769345986571,8239079197257603154806738514160247323532513443498181533708,307088411101201899805122574,149555675508627120747522684244203806737,205376111180557190199366586613709807642,33060384775652712030243,13630789516704225927292148277977125,2268149173217337386396398395434,2268149173217337386396398690347,243021246520722781740605485,4090301392622498481252409876528,2535573237251068084749592993841,1822468997523502718130885730356,3208861485036234814373688156214,3783299521305122776650427080760,24339961177119318538453712347701306,2535534551182010439466004029502,37192869922289237237824,3882326258719940343936451813458,32616690140372225663060,37192960029470452228182,3050406367162404153155515981911,39881383658228796870685496806610444391,359059823871623119900385384,33945143977044304175209,93547479476041612196188797720048296235356302778522,4017553956854800544,1393966067137518728574403801545851853512880,307093723817714270242218161,680645826161727554313344410589044968661171,3549205980934086836,93544713905962594820589013852745142046234626138293,4594082886394814646,766332913162843334262031968752533175619906785768808632,37783417916627104866489,37783417958408547639482,6277865078067716700928880565488851555979657629575421534396,37635411574486292734141,309522645467177113512550590,6277679483434152564890714092573834906645894095300889845954,51428050040173946741640770263788658663244956031582506199720131,459410703171512495842435268,276876482798848542256013509,151133585935835589569192134,459410555597586292834476231,272040041290279719398940872,372357417537512892522471625,272040041236183747312165066,309522645611327484350406859,297424236767143568129859788,6277847115846237066005252800491996514206395341117142245582,279289021235282238562312399,233347625940143951204360400,291384329711228145885454547,6277847119134615749999784366450287387818032135342990467288,264782796915679820830974169,454574999820965605759787226,251485055405562098671165659,2971186666095715317053902725340,3525789856442185959491767673053,2268178192159897108293098447070,3525804362961725590651708678367,2486073775323033812326495166688,51428074545133533755835643792041699245400413440641556840620257,2169124850849731419436969730274,1238086335987229865071686885603,93546720994809863612165789356554606359962019340516,3050430545678850488933465333989,3525793483957514632296224039142,93547211888909203108088363259867442411540055498983,2535609513437822187798076268776,6277700436983260815200768327647387724945727238846901821675,4129922732009214690340228735212,3783298311641415384663353434349,23122858178429835316226752189702382,10304702164989707639656968252465391,10142403270453049909069244167626992,29856964834787577992600490628915441,10304702164991478743359784409112818,10385792185696870026159227760058611,33832327020622881016240913838645492,309522645521136743473455349,10385831803403870788840456084300022,20608176124192823071773857920721143,51427706680341154477775645162077746675034676863216362980811000,10385831800987052239343518724268281,10385831800987052239343518724792570,10304702164991035931339861804753147,51428270716533924500986939463548825241081217732343945730892028,25070296340730316931745904729923837,10142205168611741242949953351459070,19960169089388443691848181800870143,85080734004719403193737504735049457920,249922448552422045979533735536020300033,3451264842251939484806052446670514728762891273055230446569812724031746,152367255374054305724008349510814931680996633026821,128617809089700860333219428829049656055407378112778,23041728506159402204740819974922507,696981374102783342628179200041835322286348,84416120056314322650048645561361768718,9317956058758073430759218042018397655946250032988809208085,51427633159473520327838160980314078269460953328517402529800472,152367255374054307590207914121640978149123480035609,1677068371670753600593998911891938563760416,2139417916241367092773257388322,2228535088418015971499210842404,3451291179766721048875208383890599189279465068120021227652425696321830,3783299521305122785448399151399,372373503224470152516608296,372373504827760416759914793,28485195987986680095018,2535602251470612715264715301163,461847149182795861154799917,696982703574088819461061451322748981092654,696982703574088819461061451322750323269935,1257898212318209692665838444851,6277787250912339585162775304478590615595077920927467872564,2228535090779487476296339366197,309521759915322405422932278,430393531643407235837731128,297424236695074984881856827,309521760131528175302451517,1065605694123323202886403400936096342299163153603371329,766340586447722063988387823800330226393152722105180484,421298183924802849461472980592521686587327767981200744981445648711,766332912582893288012719836222549535264787025481867592,421292759601591276791935144237893855855400418942025431825096548682,308311653576219420471173452,308304569071606643158720845,268410017024282097609384272,2535609513438380704520614158673,766338758411036650036147665832012505854870632118264148,285340734711847580704874837,36602663981590121455959,3763488851832612035582506213721,61151628056158386069895997406646706522,2228535090779487476296339300700,3763492480381246611295070232925,3763488851832612105955277447518,10304702164988674333771660383986015,2436525943521749829174854394208,3367308141019678070733075489123,631635859755516942799583328910709858902372,37634727007558166061413,32322569069099636367718,3819448340680712552,307100808070002313457344874,307103760629918017554522476,275668146464145609403310446,24502408684908899884795727566807407,308312981777786339131892080,291385954105731089848115573,28272977344648979739632047104962387870491975498598783584607653024811622774,309522645665377289028510071,2535609513290770771524779254136,51428123614927875627955993909982565541190087286587576617967995,309521760077484977357627772,30993898929631296775510596485259646,309521760077484977357627775,2535609513438380717723344642432,2535592584787088904016773521793,421299188653453252799937071591271485516552663530021165236626039171,304684285785520993186750852,766340952269407640201143408768653255756788573631062410,3050424501049698372592063324556,299847992103141523242328461,2535602259293131206179828703630,421300393955117050413429612230440507199449432577581624709069840789,279811905220486822755186775288039219607,272041074794409176534131096,188763032863108046539581712884396564889,51428123576011376475084485676241623078340365772955817816269210,309521760077504764539871644,3723878398533368230394339828127,2812750897528702763806730068385,3763488853161210035821708485026,10385851615280202705440965206057384,4278471909355921905637561999786,2981070844629559877958497608107,51428270746471325957959021314621020299217373038278315311800752,93547479476041612196188796509056441284471658291633,93544713905962594820361229254606760127351488881088,20771713134087657849712969605030338,2535573237251014039348864131524,51427534977982853489033935916568297891619290415705415144022522,2535573237251068067155528163836,1388507594806697312102865046860434286289406,2535573237251014039355041554943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 681395272964693012357195135583415278214429304606419039245844970166047955433391251482481779340882490071800637028563225392700651899213830760212085702504692466104148949476175362769730317971181991706120483642268307111803911511659346342405250990102564274555299880483307360538257140145365751443262299894582196664946690373059904363654854485031414675283690006433522453828150346953274205092285018043723669222433193961292372293435885764313195691591008376824137165334622276792676206024745096574439495543108421907666142321140703588016906172888207864289816900862164165467879084476716270410554082129204921547985037951353434268348305684266396383960458152608486890577446895536487961386818038029991215828787635791069719607128284239266038092850979743883796626077217353832638248504780411585323792462708659608354195160998859044742813476533458100026605570324206406168466990258948361142080593536764634750923973445774809815190346762340968450000360337204760430708518467779305001841009091163558171782281837439627033729877949751683244500970458852255134191335308368014919894708115199427345585619932712351047075055775210806254406859027177708817505545437278541146822566998838729453577924874801075213615340816970386952916937835579932450349392872592146052672140995136854423740231749699546480529280510030955032581089365929213577494748008264232795381203975939329696218230651640868090728875077277727108183806163368231346092615203661938570828035802967985832637706843550742616819116051577709607065631736682110667995583857845292391770007742231308427101483860371932072149795873959018267387861489769191560520938370848301337088765134524812561582527751973877927964954166896527221238513978616401511528717556325581708125117137007261712320367099348981333781157912782257355163592128169105918750771371173208088746309950103247957757971038379341625303354610517121274960930025087579292178820171766600088471357960818535734915091574214103687013205813959398022606866385999076478211451474070946415467548066208883954452126920169917535063690033396188732471339196848741321254867507333200076129011619866209612635690413034777076608572846281929449581301469056667581749184532744941223514837652987349182207839332797721425966610779982733498855922239071235950262384025366812992641840136317505101777473087678843477119138447583461784071786689832151781772265151547280036058358075985198506077877915314929822759559000934184431426816668257561153009378794489952665957485929771625085630539269658075974474330959401331197802113756030638057918504591363040463851751510178624336091107516197372941014449620534681427816464496697380445256767862368848452019731707475661448443320237065898097043910160766194318923886778615262489609522515122614220370879552575425398038716733090150888868711039164243318004683346501756008094358617133169435837563008994184889149457939211086169624533036540153197117206652416222389111206294623655069096978795902596396747631484281599840142363426686558066144647518304642581361504014995731115619360947482902056349061955226450522472996726895817766995948101512739217548022732773668237817629410740564168337120142214002470068641788282508827285351989994854953143683190681930119048161955481032602388395993211925829480252962089537307052883065405662215441913079492016693161164701250071742814058484576823882937908507391700227282986390840160443661164793718743795429505061139926109198305417775519423158460112503806029798844199698258618131877856693937189061599655747484153786960774884193379191393825288681910687913179616750598880152169750330809241284268183649266452857802269184196396837867438215688491408961587530728109529486311423986192249350670707066404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535534551181866324276317561445,766338759659878381153862561772519838958554426549641954,2535602259293131190792571593443,1257898213499792219662293148389,139590177919436654624849254991234444822585609560809,231611678159808681175830222850263490675550815550980458834990322929183063712492,93547479525042273032803936458774239705530925228781,51428123576006990899611496868371915318355005364008029760430856,11419032459223949563032376617993839731991225138,2060145019929713888383025193779,421299188653489170299335924413428264679477147960985035196962612022,28558900518836120726630940724339512,421298786796354517039714611124238662271651160758183224110271079225,17039707665120274088873382851348301961787220796,309521759915375181712630590,3050406367162404153156858848063,301050571432061099081245504,3723878398533872686337485448008,372371142041228717694526281,3050387024349236269293706847051,1812555803146926324958976582476,3783299521305122741461758976846,3050356800613450073412544406351,187009079671652464451577363012071054064543245601262062488246987180875980947352423307027280,19797969284462789789188843414659921,28272411108421215301213842202428105318057338633403572414775144472211759956,3723878398533530359980925166421,297424236767143569740571478,233349692191672781339009881,2060165574029938664904874795866,1339503611224640976504080513083081382503260,2436499347153718307328715694941,261155133526676650779648862,6277853102522497388678584513608005875029930634856006853473,28272154982345457308179373042266084904273847499514607417559742852465042274,377257187873426513360660528971658474828745453663905258449395631161492696671075,78947109103706331438563774512424532993132329106145675002913636,81960117936691938205204953435564212946614199830230886435791718,79549710870303452791892010297052469042830895339556697182839655,78947109103706331438563774512424533066885069216888149869601640,82160985192224311989647698697106858198176735093711260673516393,79750578125835826576334755558595114294393430603037071420564330,127326466643451913450600111033094718313957096080933053787895748992446963168962154107970411,15542781572687001153637708866393666836135977747282484493135561578630278396486451667821,81960117936691938205204953435564212955079484688809674670875504,78947109103706331438563774512424533066885511938677744882951025,28272154982345457308179373042266106685003786470760182076474401402963239794,673062790694701563819193947726699382914083924177501006087560831859,21371255126686716923809593390691812668725673910962344815071924925492348049165327213430,28272154982345457308179373042266106692980128100205756487926057260726559607,28272154982345457308179373042266084903609639209267987020837802115900515192,10013482289294009169301651563779358648329258953610751434642689796755361997865817990580502588957561,3451190793743341956564864873323501346012419470855957292373653403673466,177062614943456731608469718049134563675805012427811155945807773670946947995166732917547899,3090490883059109997450531053335826225797082771702618710509336573653837442518819708,231605493615373986268605423962975544324876865856281916661468742772593057276798,3451291179967637461004525589455532146833974850372783239386332264833919,56377825827973983314816,430406665797251917004546945,421296174344935327146225955068774155933982315485851091114020840322,33102090922442304257551995165156227,231605493615373986268605423962244615051248500620452244538816760916626077066136,5513730381370995210806836819777121340937933055919158362772910507238305,297423351251339651318588322,23041728536384761700718761182897059,297429254335577019732665252,6277847120229849931856466717962433774357491662197523653546,2466273990020326920764349260715,32616690140372225729452,31732093114755835896749,2386991416988733892787251749807,411052931922660649335399344,2416724952245188803124070228921,5709649632595450639765904421608069172983702458,1822468994720084232015351915452,4040782583748739252703300101054,10385792160306032874743317551555520,28558900518836120564490359022724034,309522645683327902709425091,28272653747941420573279366740319573207347274790315022794233815279257166789,653316736006847091313334317536011176378912445674297511459005080519,23041778053986333115929757148324808,17201295905743802140002026839483337,51427927359699039165771248098867681627508925012801669637252043,2129479336930903436314551296973,29856974723800339790458168908751823,31879288760580645823442,1254941487888686881054813144171210041926033452274402475108921329289038603409496696239964758997,36602664190497867604950,3023906820201878759700906595087976234491039857496570383566557696544729438492566489,28272734688672925082065313984222522755124391229408757648371189803734442973,31436620943808122168287,28272154982345457308179373042266188368060484753565297082815789330321318880,2812779920013091336075074249700,1208826539343171935518875293334841816458213,421292558734335744418150701491303085174676106536597234113593123814,2535602251470738818253036757992,3451190793743341956564864873323484726037528102511697837880234695861226,85080734054256347578266549797810119663,81960117936691938205204953435564212967169333523039896803746800,6277865080991121192999622764658536533561912326873043870709,1897360154049772949877973279849503785224273378449500224023054418421330794482410488,51428270716533924500986939463548825254379401748104866652660731,37635645818847963882492,3763492480381408787072150283261,51428123573018586853943159385947016861186907687318704069452798,5709671416650001301326826543169629890469471231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 33852615271477168352016457753772586381649716312858318600352010193160037725620856916598602629675902387324641006025299386233989533546229310459882683696099687627151376249031878922370206962391738181796501821927543649144580042510201178112938965851336608030448106875273601104624928190742807906578840337087283484717396208887749873495485738656611933172777818621934090728677150010882613879940499239878988572691980341893198553699988188142342880842786720263092886331939135997999701549882508321627857676993913310504229208621594954371309943147819749830307591546062695029438884172406940162263217926799683445288847154706839223845791560319864677932470943451553253856088041671675746336342146933186815307609475562937030748358133042994888570427229414383963122230954043575924736967714882131199216643538165366133889295494094582823030848780094560587428271565131563695401161742001200769163139823599854441535567749713628810497714117125704035237456117656603630037031221586807574315407335474280428065835048621535685049204533243444796509285635262351687346000493031445311546995562924150034270601179718006648934681660975830113213582071694105653897226477306917105605372315045113281803252473808952271416107788850547271385504609386890361737056345365896805456445825040058837399958189572586713865846808024843158331545651915769213932573963664525224624812519505947416107342358350047873933088612416178139940643192311248789250984040000195017034906200453483663311014659606511251381242622242350203605476075115916031464300373477439862709780608276130228869085566867368652730354401954587701203732849036212502834337014610024724921867345438060424304052498847725411397772599643437199190794023308419356003701407735803925191080075778073363923403695578128893052949480593091109417461257715962223797306372652650487733339163636986044123360963982234060163590310254279913171800400499795402767094337289021617132213970332695059013521623110538892636661480658869754586207036293768702402331228102992970552908462190009045890839811665850316502994758595984485214268187487094893191711561511045432047574142937580388583988553881361119389146765483931855126953247009113369218128497893400552534684894162491711286682506960052912346796828607937876376122099011310801532850080325184361339388873840993014266867714382402963676338575724999621152958525402329600504340729755636722213298150753113347703055176393409806590620220766090516699239948896342661874649785077909182311446656037816831659066058684819627234409172571540379270056609225098006542086223907536290065140615037110247514391225242970930672434329738557557396032786930998451853859371860156047532738511749551945758985346169306845184126680611373775359735864520215869757339174628470989136213182720747730405696838758277043868466425906558769896245216611766947580677506761235130408249402719792687044784266522669284956153532041873541016325291529294245741268095243481570370614523795136718544322180067955426124791807845824304697805920812705726003612045229575316004609961374066976662000345541378467123290877141894987694503611650396224286732062559237590079855659271316415893976663734057464785325553745245236304914793500627801424325679565489317154798897386020395126063065680744392963463132933519084973353698822590679235404344932883500183292017730166050061354837720714105060970332168)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3773381491076774974134491948033,270825949715664147240854538,3451190793944258263937033316880459309390855811926824401088863972795407,6277865077701895080686882258733987455006026415950238491664,3644649027684030510063299109908,85080734143402544896157597950016791573,10385831793732464303987615941829654,3525793483219698919139366249496,168832077873166113074428949717641896986,30830530399284500387288126004831262,2307781390870665064049204208676,28558900523671824005078462306886694,5709682307680071542865517786882694772717397036,85080734143368687593267697174912050222,421295371660562887926765638748285512917075747160584006921287541810,279288873571240062810694709,2228535091960331296396007842870,6277679483434152564892708421375061792256922277763138102327,4107678717906166841,275659882106533243115152450,3723878399124258614872790279235,421297581470200721959053001900702503745622642335168558067627762757,252573928583635186298450881912705524807,3783299521305122723869572932682,231605493615373986268605423962244615067580059822429313829897945088444327928920,168829156730813002631898220388966605914,302259054529800367040472157,10304702164988674387810456792114271,127326466643451913450600111033697835085867684217938971905600021353122546557931577728509037,2931607644130073821478550381681,2456294297195490271577985262707,1897312203697143695512415633107689545838053295304661713404942067323367022632576116,37783526016212301489270,93547211611204896062171696183940996435929587950711,51428074560101869755753745465827738412984563006191780750599290,2535592584787088897419703755900,2535573237251068084749593453693,28272653780852114345996000765503881801911987784981120650986556278118458496,28485105850014573929605,15542781572687001153637708866418186772098499859771888056148786749375318077162607813766,6277847115846995291342002841678808728627665385408345580679,309521760077484979773547656,309522645665370691153437833,28485069849815329580170,276877220524476501689410699,264782354121709476276446348,309522645052762382226629773,2535602256193159359715667911822,272037974534283957713118351,766340952269407640201143408767442263901837688986576016,259946208121448173377922193,309521760167592156693439634,309513495017302269079626899,2535609513290716706329354675348,259946060457416992473523349,766340952269423973754755613813686587367525771097056406,309513494891216874286916759,1257898213499882300444222694552,1267801733813949064304158614681,6277796225627582333712847228624972165891904774700715648154,51428000967383160334652463451235557444742159177390467891766427,3723877190198438989235613901980,51427657637490691416078488518491533237986688467127827151889565,1881891329073755308344841184414,10385851615280202633383372511421599,10385831787685473950608843332297888,3451261558675894175056801023464663422256395413746186236373433836807329,421296977813957456641363736940185539439344043683180178645000660130,85080409446521439331226377345578443939,85080896432375420562882314982115386532,85080896432375420562882314983457563813,71786750255154611560057517348058440870,658861771611115532760543810088627452716201,17039816640556232254009918674562183241630753962,766338759660052608384344372728976844102862964446897323,6277865081356363031977419594069948766846391999445763269804,766329988865994779853903488326159412389134766379017390,421296174957978443015445117201481967829578054220504594973491373232,2282725268539592218175699861915218284218725517788929376226931241609828048971179186,51428123608940470222490089486745835443312248956686956060124342,307095643288031797257184439,37487819466751491220666,3451269778765635974340605152453924782143063939771648775315239445374140,2268149173217337386396398953669,37488107697127642145993,37488107906035926082762,29856974740725743986920746115441868,3451282953449383286086777684338902162894133660815324167398107441964241,29856974723800044444341829394277586,37488252056408374027476,37488252021224001938647,36602375751213432480986,236973665295006919366976731,231605493615373986268605423962244258261112036569069186701071327275931173856476,295011108070930515604153565,93547211807209533250625928508964723127499617641696,2297893588806168727227296031969,2535592580064181916615486481634,217632033277260507711710435,1285060426521840917223159052494453521687784,3451278006288422580370815927299840227026962821121050284071785608946923,164844231250270890557362369942523749613,1897351107571985900617099290513224815126779125699911677951908898626804068199605489,3723878398533872721526152504563,231610242596568544721143765987606885534146950572098644243621324170846306477302,766334374129192001667895661840110485104356396490990841,51428123614922396424085475130953517463619995356138687958525178,766338759659878381153862571678458447656768630091588861,309522645665344290794284286,3451190793743341959567886388703048594388502896384235348316967671342335,180784176036588914836150370941794526465,51428123608936085717578096777991224388814100107627988262495492,2535573241235889101223127459077,3525793483662492838916586087687,10013482289294009169301651563779358652145834921366639500192511416147312484803334809886799352177931,36602375751213969745164,1990830050464581201713596867853,28272977328190719898036556580146321893251168893599455022314849104911836438,1633520203991203492749241836497716188194079,259947093583189105867466016,421295170008657665277348457183691310418225750424045812109626746157,309521760131525973862294831,2069085621009077348776968584234575009326385,34978215690567396074802,696982703574019445251131924344488849876328,6228804263920781679930363792345498508363081641775001412976,1882540574994625837862326356378389464828576092963837311106157786272362689888658824,2297893584083135722607916262837,696981374102595161235098221051679571748306,166172485660683059953377648982088295891,51427927428541612290606099823116066293905432581928852313777635,93546676393319466550919486940386431740719985501671,307098446670588099741787625,252573928227026243896456886648697660907,28272977357814221352718978715929582610603004018577013644571532531428926975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2202978262393915312756552014847516357089902342733436774312515102374838886572643947134555422690372667298316714429575806788173612362457218424906085499905351804546295090160074496190558719870711438397811621180528031638630001633576589699173516310940533043840637345057166415343341311510807877104993874453087416146787906897686540708489571218826507603463347107983313846557079387058205373540315681055643110005945104051556360173770305873266764451803939391266712902204064415694913547363329386168686008188940690920903563966549863307360626722296473910178150356804616064416544750634645544562398522770849161822874575674156478814968126460501274109208133190338636442558740881493949385207015348118080043226245852058357226834800552507528174107015477569664289995031516515334115693750985047099253233476741850247884692076277532331036754759721005530617515312132436105924297719004421270941936709340275949781595616502241081173137271694604044328350317446095193738907747840676587987722189829105334485716585148591983575434399146152747533023463001440070244220788875825072070721867863882886695824918280778444729452624423891472792942914013089625317127300828972598895352090935741800538218354305138466367211688028594770888260559969722474390925724539836711803929594869245589876751530716351276364046665016896623745529399135251168814794290422960082903167513974198202490786686258053875126659411806266860700993556043536290275157272476769807667721907959818899773277473207909862611219564297573971730942908189451023628534194194393504303789664177505570607410140161814732719999148728951567520298924460298849619848350152512530447824424213637018797789842771884343290637591257608025712683517905502706419273486745908222923108643934508034289125135729967962788094470538829504659984259065353088103999226459049905323406931394531891675680488331088008364898320449497780525249777173228440284382913109737430043090027676359220172032694299064337508483687054645270255975865998102731625838649169273138390249053981964092891645542406467256812878396485839800673362054483240207145518448969462930218950204986795739841605496537017607314842767057034439848681682761984775340262511970376422001393235687873823424867553729657346572606407606088883473703079697878438072759241096964342411300539472767821335166749297498787989838595702486629556819564398255696532420071737987798811720740815548086889697090151654430497265312698373172908126453403087182432924613073229819904420933819075010103033995910281382824809706042910195804114499902632500964728562178339980652594945255545846341850715193185076837160369793220606421487324350475417078920002256457439326593688178942354488952473074314803862684914054237124820674338198742394029532013735635392176999770487598961110077488430392459289911561383197739754027337078292940408074597895321182413598088040247511246799567593226168538440461371463929415493702797854548850154621319711449645753514405769203145344962046049137729709329843184851183167916727426157298726972737770535201369813113067039757993409338854397680080622939057772202824944643229266408650778215397098183230495384698127578822290189195367253775888598196931944088040368976605986596316354189220108372151891346546616235406643780337080778407833094872765377075666260496232388463108501117017801002926531268561489976686268240222536592660721415640908496242728047862554490076064120687147266311077560600032309746871278603301931209552923923404448229132296309807255240884596819485038460675579292963434137956)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20771574454571847336573745136379392,307090182313070274271421953,85080734054267234994841383487504131594,2109692848188682590625582425612,24340010752750362258767647353644558,1852180768130816098759598712338,81756933848534357692519516704634185324,51428270743479264813052909688082741219100940258532315618518637,1851340784626054464984206805778353072547454,29856964820279730287453195519698560,166168672528053819742415013560416151169,204719610572367231800631342089865144022,83085918475215905487503445102160291544,696981373615975810048128034555024592479962,11419032459223949563036003838679120477530007262,1938410545323262848902126572510722506499807,36602664190497867605729,11419370053892349841874368229376504693421156074,307102579173612771977340652,51428123608934622788671293768158804963428789693696127847016173,198284497220412425254905582,2416730996874286876269943760623,272040779574323240392763120,231605493615373986268605423962243945963551018768487231912094891350377818629873,2416739461273719729719708133106,5709682303027043301730011855023843929941485304,2268149173217211279009762256633,766329988509161077276459193299766571102990921822021375,3451258265255759405182526400114540281758136103222810049915313599194880,307093724520278011135436546,6277790243336005328994477372590981616334255738038387123977,6277679483434152564890714092573834907088579908858261546762,37634672962157171812108,421300192450175736243738042900830525621782384770663223397644150542,204721233600967803183480886202287138577,28272802095122213887864783515047715216547881009401743559368285347762317076,1241493646080764595533048503130544547866391,1881881656486462648809960187672,2069085620035798989999774815437126276392729,51428000964389638713845294744343555519736251618266840930101028,200059199197423565285722829818145580842,696981373372061950192127880814220390213420,2139403409131369572242070611757,276876482852898320895092526,187009079671652464451577363012071054064543245601289288402212481320272049034247277935535922,22828256795856013726999189820809454841863189122197355714744742062708344295518780991284,252573928345834637301749856926650246965,6277865080990987388527766804622900324510646071657560975166,3723878398533872699523302991687,279557612579440973472022510370577918740399973411836822459725857763668110026573,3763492480676610742041685403470,2290135968987356698091307105356527458447741837886816516188172795952226312476895056,23041728506160583048569716004267857,164844069377282134536930393012661528404,10304702164991035066639934303807317,10304702164989264179208858186852182,24340010744287881575528233358894936,3763492480381246631096749008729,30506011848043778176238358417942362,276877220794718876200478555,297423793991242609478182748,6277865075509330474150103649070205496888977963126562924383,1393966071762264652192001825802510364616552,766340952269146300684729837564340405745457694544144233,85080734143383199721626390246577940331,696981374102832860234769138515367879944045,3525789855851890149130914539384,29856974723799454148540266781779834,421299188653444259813961309154356604514514079773128006662408808319,2357267558304716979222925649793,285340734711711228644992898,6277823172431001843117427965670775083971006299282016216963,51428270719531465964828055043943773790211082038568868967262084,1043089252487465340970511626748481194649265816039003168997782975593763594790655469633590962175]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8011097481532757452480564773100195196418489693227256160033276153607589604240880849674422932180947807003375518222138060533736021741195357606942024299509858333969846407636856435756557200913005649048201140965691340629469795838353631280239112715141606757817012720372566005552114867823209947170819279134149415640885425989062188896791104669459735506694902315597422017627842360923492490837147073352465495189180246085553741731908100299225258601118298199280121601711569380007318933783623345619682583851284828738765688714348443522736334142678094133751397444012188615455064600921549217007710398600867217712515777545275471453983675342449617837453376264261757856285379983236502932400811381225579575146651093132962544245521941649755533867354917469723637422630811725433946983955945729270628228452882444991156183781935811660629407572910681661649925780200748289770086084485058967976072640434721246753050950794499270039233804596809147687438399787498602463932171115606074676960710772885729408546596729149974895944912589992092868269547665543249948741459296299446676922695951552868646239155432799917667854562961350808085556918923412982032623958151844253482078485111818684589266792095020721732546667596690004527643306606373713870847773253252454676211729527255336824997583524278348385817404882929443941191987843229605461894910689800349376524006881034259708173312307179224675846849328278698488852357480683450407817340291690217034730883701647067285475831018507013012088605763078306916591274048803914128384550766191315854068539990522738458031861733177912141142594731549500315344557286569327106908534927389895700393245340805449633518058877214884576313722261474187872912979463088251339791324665292877095400349746533954003557020571241360396576180580521372971177866048791322526316907292665320916125043602083583437401480918955298580194815525352043221678583837243871835238456943629989661584560913395617928855635046159811180540950569277385629663387889551962855094488369637648314448641887163154304450043752231054949251288777486159858474130438128096200198995174778877813485056788854414466524718648339921723224065195682833217900328175656920156742481639121821998494100397859225011676263331938612984019516446118219559209467600901583613313910482324337614356718534038737101559147747553798150031288088864865168987611812756743390081847152418251701205064921096505424886294446416517149414782614670086949938324326186909966831618378132358838668602427148656720063305532555861880259691143295159015867921175054287093927592440068187716130851174533551235913644548327544920783972576798323422600101791071601485740503059702865478076654188683363752100261881590552303259788440388678149489637850498284898112239308702638732581130857594003391099465349910458535461075216194157750602788434940554474714261623976135929070605332014013802991253269966583416369696859630782337411658395867042275824891198404050570096114659299331357239779846757486996300347014628395100895093378384289260297351133140787254783514217862715341109255536295925441524879599034941849895317234518181543162357454463395747719329310493101558493963333214563506467822101342013678606459682443904178706104567473794025682848526406134)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766340951912530382810204618317886541484599953776355470,93547479481510056495386305947007310192791571048592,309522645521136743473457298,252571494337873805696006026174830356627,31073919316944844212372974356310170,85080896313541645766305691673683798171,6277838139669359011764703990184882644442727907483123624092,51427927404604042838821638449880120280094062011489083404495006,28272154982345457308179373042266019564742324189325123215746014461099649183,2971186667128732985183248459937,2297850062605929531583268169890,308304569089632041884657827,3723877190198438969443599296677,2139393737577238715814478751910,93547479220146613653362514762549142410896136906923,766340949771446504895687850572033654091471991629850799,2535592584787088871020418607280,279289906697023172663290034,279290349526967332749224116,37783526022810445785276,30992789678531565876401078630066365,3451291176753442565525752202930174313603181267470288575405079722895550,11419370053894783790455182460901239487061600448,3882296033213266749974723176641,766339490054015794516428773633789631606391625429199042,309521760167556972321351876,309518217960358054099691718,421300393955060173519897241581296321163643415560839085187965298888,297431910666723633908623561,6277847110000275118172038188913619809502050912208785156298,10304702155317857622291826936686796,6277847114750244642478266795578082103978818966544228722895,297423794045288006172780752,2535573241531253205581731506386,20771574454571847336571547723540691,6277865080991121192998957988371656685469247905167314430164,93547479525042273032803936458774239705530925230294,18700085399876339451295333268809468184320156313549088574479775060541652039139695208673,18734890971280683338805466044229316022637603045,226096285172231957805476070,309522645665328900048005353,45059722963003497715307870434045437492296693536244337924863976609617291499,2060165572996939028769177807084,188998372617291611020198892004658337424942146353645015539338467888808370422254974915455216,33832327020622881016240913838123249,51428270743478170069487447373404918343193718158214783353399544,2292222449743672630152914331697530260072699,696982703574049205384822085774369082190082,2525623776427347999349089085700,2228553227175809090344280402181,2228553227175538874366638172422,766320854123927759133139241113545916237211287273515278,34156647478486546852604745595627791,6277844108440172379899147027970178925477548322252599503141,151547651352256277704899360948865116549,308304569143675232312928698,6277679483434152564902678199280631752303510080868064864735,37488107697127642933728,28272977344646970159827389456704752108022803285024371455863806550068341222,1677073688826214799270886108572612496599527,281709381649680333206661608,1043083780656840122730312595650103938561707763719912407105633052628644149242491530590926842359,33502710378242754947576,1043083780717570780310026086963132966701418798894347760488621345921682062102902294320386583039]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5125048333821184830370325331092535095578398426330239526197793308780127593858721168194139751133717552682415557799292792985964543028537939776825150117218244148592496530159151592383456744919444367610513250486347175700225353542203452911058802750944835061097842140507306907323299826008158523498791462119959459785207832651263329345456655708808107294412087400401880982947089961769028485790494140655853199824714087710463910850552084750879786773614216591200543858711297484976734528461637783298342762016770611268409122560397476096346896590344472666571246471911047546490508944879320419739020619939306214798157566380846332181061755227283388697954254671078206600083604272954183099884793431965066696531388983987686996990400378462934823824955699446488103437806583367167247966337927456102382985512545015272880643690966123988033930199771335661846137802163235969727898845421141231244495148775064217443866936615889162934852138984048692945578550872482588577935018076024002760657792198204635398431292749846514060403055380746468854547798918534811074899703418510370174496930198747330366384727569610286940037296788830779574294218554460760418547739629694265851233206676511147003635320043125474000547314816500755302324558812304299584994522417938008332643865230211795526395740576751651428009940350747430795964193715390451119658459886497111511910388934688501205403513560830341676999135008568301191051143319146615565323848456867453669478497733932502481583874309506595789878073632529397168391551758090428085300881062675850850371887072931130489333758852299408819712312536895405153756592107268044819993669781953009597595276528360277406439235275523157904083419224698106848148563930444373759728665732704253107721368444055141917729350469139555990996156653228449254686706516496178601929130732454134472886168275846692949968307044910957219677615307514574084988292131285794267417323728889128340164542840751808730671984666646638627208248900877692584710522892754408589623596655951693286578450675839132074398134124664984929474454284147619002910755443693610141511077910174921674418535584821965875244885899419999594951162093480162530065524578890182751142811723724262722539566447536570749594270559331040796375810926693101908551130689444812056037996428776727887019279775208198333826864091005978827970455113731887777623080007874873547239094109997906775712658137326949324003156807787198713709665275157127719091454144605321677013267612682645471359241575450779518803505683193416046649804088564344669467945055364620943844641705841687973836227529575645952048517906824736678392296423853855692432750042458275221000537530509890157776539308456781445762343723392537574210488971651996150704324766475660211739742152529569494803763651584836780248912115183246102283566448458644655130370727688200410034788611091945531757154998686716295979760564067660017281553355584017472928498631688263677496018921632985863080154582377895501440997019071867369852514070496853587904732266988968256507457983355256120231150889731592895734403605094989111220519742042653384985689718481607793144329707754760652353527539458869686778998542254747693915664)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51428000964385254208933302035589053407588780405675879791241735,2535592580064055798231049480712,696981374102832860234769138482382531111558,10304702164991034832428563350661772,93544713905962594820361229254606904224941741419313,12657481490888599533141491905178454,11419370059209261844824699126692366853783071575,6277679483434152564888055636582239680963215345596022107032,766338757518985062693968415393045947161909590675925922,127329866736428278541827186112838227640484639400098670190928933776434566695829904027790335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6651789940405790178327385438994008807462510428359930551964035379107107539668006517105704228042309959408311826654951503117741718016469644865969586475078797736549955318928209397349424851451084831426291784433571402291664134997629751003920116905109466128098042446609627392307024887269115379348213842312007769810820955322262939915137794846004701709246233204114261128934019476889103837664640908115674874790818432380173408781127497964560727969690572791046857579354596086938768455605633020598438365653368881947038456219722896548424036421800613695684725952113992977334142262677599972978715825551781306825331481489008989290309258273875332965692965708412383051329866769571587083187552428519341262197660574225174743017904820637001973732180113811708490522851632616605158799012833722663020979792346641174239561204160241092642011756278607128245522889772270562469294724829526396122067765727426220230662627270560550246131842888472843686105074605654286788828522081738035857578141599653090199743847524727338476387260962483239074346196346442920281178217178544529975434965879856772652125040836888600044243669437221495776153073079718961097867060299557784659289100051791833099945752168468974896473866041136317793955738868574658007882158325865493083126115589433421653614201028644538451965129799582594468545452978602326404017244962065707157091737045119769161746253019692816657824194910479274832917501225682014600026148596938575217003442701124070372045556955461282838470385931688483631705284184721939721964464358615668909932424412182412077509855294857094585681827577683325747778289224758585175599176135794093493699732376521176092103345158537378115041422040681963151579382727985267013173111533207335662176836902011263330704542807175037876054125214126098890945964953324036820840051589255691328112187234852452648999563270049251952868933702080573101707331103787729664063041827725638811622706174971270048576539138802631020256717933433762759320647480356979362344797178368927913173179808284124642950371361531813844593101381107994272130271028504613180180245295703625750342395093537130901816966652379881288350597501384318660234918964039259020880615284879376784948996437494794852624998305981217307839025349587199158245829112295972107691541028466031979639094220409203300765985457627066701186850534962265730375715005737916435442641258932740840302931857540243889039473677743226427457041584303155174480888316422622977703236151722890993518313972699423617775777715853088820244731456405912161034958344116054024745310778869264890661650008712826317659630780306252639403808698292098918616926446000630726093257433508233753209999891479647921786555179694404660883647993831584865432903335789400340350224325555747666871280873730296308271501483459234429940649027842926009630174451034295807931903343674007847011229897337376076770328772)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [459410260233473144847772733,11419032459223949563032376617993839731991096564,3486193911581033170746695658742,372367009952535209028398333,11419370021990553424481519041370727556769557762,93544713905962594820361229254606904299714169810233,1393966071031721560597864801077677613886780,51427927296841315156581667677795637158017184234993609345871272,51426750328292577811552060743270002776120781484545485168192952,51428270575842469115685939947529718827274314832556978472758739,3654553757219497260254886768120,1043088755103127714489174592455112656438002138184604610690231017774682502777256336638786416127]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 618995288027371371537341523657913958174326614649163630274806000462153004598997995384926469022147441465462028131434593586225099545446483008613214358585189517439126374686047938885326513148010635676835864179157465239623989293125332478252275857829521851139576862613885899414184407098551765982825466241245741437606747212848055288940356601518727272359936798733195502109447747602529408231894735373979286838640476671113297477797673635866133830226745204488628801283901590436277503399802042817675189652025399882425327451053878671412938414171065666542582581354331564872018549278849039770714593741763095657266404477057885703930410927832997806270961262201068218446906111877359040603671992023856100124317609002168554571163945919112530240114480506954587520720693619132846611103617688386473495728084785732206971859585508490833708759502165574729006213651019842333819204499057010087752857673542054396335623139504594911373469161704336303951158215311506130518142086503531734217013093795067194338992037017495677130459047829013967365482554216166781432592915207198001425858314295365239867378090482281462216996752914712285849148886639942147729641624618983330218437867408590580144841338648166208609711443785501449501700867198293691931752513152351501972398328799358610005579583556980434068951964761237526210267148506193368859965157333077425979802372061936528702541784087232703758932221647509089605676175596062224691820314688274286668261694896149240748691194219553130747037815980156218939858782364790523037318445751737665444364765773004442065745164399193651051433972994701032191255300195793571923943870151393003032150838772504143065744327526344977812454453243308957633145468122686966280897884110164366898139494103250582787546984361131707941208459905651326929851383213352252538984345833755960220802189164193603004678654394634149287505614092745119100183869943587809308254094035206615825386733758165666640043421411558055958311160088964924144780584078651397056070590593671104157152382579023225418241712907952639411270417490862443668510749334554588730173476096548513458623355867732346201433020176369872199249774278640257614875351840535578952990052706732301534037194571650945869106750117369272137668920657160318610244657452694893900960224364886891597938361588904049760052963128174855555290832432021157886394703651835781311126470538296260978043388674740504809904305115010758936488778165172913957369753074554290687920639585131346116012047419112315183806414704192780501622191984273529272711594569827400734455723711360156838513589506377923589989633489857902117849463473825712978476434390485255302734385134584211509536840253763398033101263086732115728611344473337575168308375874096885873479587086746555577881539191686862822772449246961749192972085992043954740862813243510650747771539876072661108270219950263524057961614413584)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419032459223949563032376617993914504419487382,30107896884559181426327,33650104151658129174168,217631442927400348351377049,34535439787401395220122,275661653156333624854228635,23024130987472599821980,30107896891158667112093,10029417137722694334673791344861677026144620983119050321572,9735177993876443673868988715648817662889823071659798703781,37192960029468032151206,2486073775323033812324343787175,1897312203697143695512415633104695658708005096103818907853462106766391405821111976,37192905966481294405290,79750578125835826576334755558595114304066460653600770441785007,231610242623533435133923253236477638565280654992664994913842716774427891510960,34978161645170424458929,217631442927400352914779828,421287938689372797432234481606870694096377942201134989975614533301,304684285785520993182592694,1393966071031721560597864620920497033883319,41966770041561307715504491795202197382894345591281828934611782715728211650,6277790238951500417001768617979923490965117864634700181187,3763492480381300654498920672964,15659694097567212688447393966239434,2466273990020272877568820817611,2535592584786602442682270527180,34125685229709099204708741685100308931585441940836548473913123830045093594,421287938689372797432234481606872154835959679697092944859922312923,5621570168039597769985504880125201863478801427469007567977472187969245,10004897209068840112940057792427272087619373309058525966046,9612578350607172565200320953476792936612976093779523808991,9735177993876443673868988715648817671302475223554211983072,9539018564645609899999120296173578095799276615914710904545,9931337423107277447738857135124057246805673831193713061602,9833257708491860560803922925386437459054074527373962522340,10004897209068840112940057792427272088209741185807362567909,9710658065222589452135255163214412724954943274348110950118,9637098279261026786934054505911197884141243796483298045671,1897312203697143695512415633098702405601100565208824715992557725038962676423274217,421287938689372797432234481606873696566529344820459143552501034730,10004897209068840112940057792427272089243101158293103193835,9637098279261026786934054505911197884141297771504810602220,421287938689372797432234481606872479394132255084230355329413689069,3451190793743341956564864873323509321380384275618264777331495796387567,318456517557601882872128388146934102009619383677279126868723704228135547186929,421287938689372797432234481606872479512991429868390233002671353586,421287938689372797432234481606872154826069461551520563878361706228,51426750328292577811552060743026455432361654502974023852109557,5122811154697310933784165101015338031239979784168098987950990071836410,21614088738214933057674526129044746542456666556129291497290985578499344664520009330427,78746241848173957654121029250881887759705894890220600813170428,28272154982345457308179373042266188368059510999797642871851211208652271360,18700085399876339451295333268809468178838989917551177516746353113838023901639988555522,1897312203697143695512415633107689545838053289321837697775896147603820012655881988,3451190793743341956564864873334401016308022526744933497629277606915846,3451190793743341956564864873323509321623743431942338103095646679609096,34015257187777641686435041754174504939000688758305742940323861305253179146,3451190793743341956564864873323503340584738369630249017478520825982731,149212513704508679647768312152912596645144148489335767927491958751919070556349140780068621,2786652440900392300659080788673029155500877583046097880634851475253941606508408591,340167534289598669514047947836063129333603220018705065768133622509122567810833,3451190793743341956564864873323504004793048449889856378750066947272466,4165733048013463221073486065426139812773465714031740149629913393803028,28272154982345457308179373042400025514335234393222284788483199185252527894,421287938689372797432234481606871181181233278128753937257148329752,5500454463257262904700667777593437193883873722686076406804160698920729,2816295215745145246687514960835253259911271130347922497625924931678192219770203931,2525685431496448285460685860637,34156746505225290970786595963875102,34535439787402737397535,152215023827184312238058231641702215456,11062411053626613094114820807256491335178661665,28272154982345457308179373042355413122272818546232786620907821537842835234,297424236713100378507423523,421287938689372797432234481606872154935015440630289697210393964324,309513494891214673652789032,10304583307029900516083011270192938,1257893368645937798705734528812,2786652440900392300659080788673029155500877583046097880634851474965687040027143981,3451190793743341956564864873323496693146516834298008974502627966594862,421294165672380003408381625619474488162900928504001402802541440984,93546141175434701815964102172848860288891051487195,625343159317036278872377323314356143588915482872861143444250439646,6277862079064483417534712838740552757707096016849783238624,41525058275366711633108667421086936209185632805997761564025613611671760895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 15843487958318327286671789140155000100602188873853840503744099866110465123105390540251782692997108223226662311596875900523545080538108026476707896674703867647177872641082279038018045801434058500892348141906336761698179598019985317009435690871565317021232330174572187962692022507844103087539530591735727174375741856902410445978308889562629691693636064547827245048540981582323593183223994569583875023778161729101417103648729015291593100592691395982557698910575295254611204286818496382019026746760884876291268550570181786794201821669492167452721126995205252751552368723401254940314464677986951504335740037703060717122937019437267655815947502930271178715081761866935848766084372905852946917240071615565397015665823623606056471545631265884555245334406269741157155078545923008534956191805234338096388610868438302211082111906181080443929252799045872406922156741634690662999671653111302682560287559210121785293142812368830661356558427570561075005229632114260409530370195805764312521938393818790805519832795720941238415138739007205820176258720018618344483195264558132778884662981843201525757861378583988418734376584078992366525366845859743803945913329016369648908525401185016860268982955973785955203449199776943418474689562438433573818759830070156641502833622737104324581846151173750930335220403045875110509529535033929049689984305578496455548160006694655470053843075379195505448679370431916513516180195393848800231684264099632542513968068665869979523709115093598252072472123776135697068915790971111120423548392305287458158146309219055471840337111202589033519497966780113353178404452337889927240635437428473393657164915875969113994194423619120053735997481347490192578393645675096699398126249838670728080050902658306190911693849789589919728728511354994808870779799505843327710091755553182376916891275556812013668243828850563428617387244646865905663325318177686562094263997995121878491690013685593810163979044219340807284000275041827108537467748069934825714140992534294033484306943301113246817137991847204357284251350130520306888587158521728697592933550641151515482260773088673961332282137170104890213239147388236325051297851285852685278365212180574732300659699796199338842911313247782330258323920870156380011490685686423419602247271491757036218057255630971208355554409889354477155498767117855127204984791551006383579808439379864409328447096443255693285245872022186459124724687250360806468087617755332636650319028109286965745874822046147067973367685102409681310570527797486997641665092692167129295271035578794785967713457632019903166418818458873501245473799340010830092317196198669312908087061247764612350724482288801268862244290718132803136712696104199644230109621628070922611055712418193459855111915016199462455986085816857873080262792053675939286117126202271729576733446287857658723431324943871371444041983317333228513086350100191446091044246715625474834240059324424558613016340526760844683615284300386319153343607442915112290917732547736791943037966873605195489830392205772334741022728277805864968608202318257825402798945980592376697803632340930280547858898745079240037947705443310270671333524268488262309900910210784979001619387572684584638212200108794856772861802965268367500357032191000698610650864)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51426750328292577811682733162123537730635713780088956638736395,3451291170324856624102726926199214382467908923142788719580164970524690,231611567206082347112285429582878336305439449224543070201309736815941245022229,6277820174889537865886242102897006670260967418551272747079,3451251684643331180889950350502780740940671719538757016256385484370003,33242261596937098542242350193859663008848838400588237202106449402205581411,93547211872543747699446113494375423697145113784457,276877220668611490638082210,199392962408628334090450975320923484323,3451269787604751581791730511981393249503736401975789084299934802817190,93547167009713834224628600726188430013487463706836,299838397850307482415706325,295012731564574978445979863,696982703574049205384822085774369082355928,766338759660052622341562866836128563312068347848732894,93547211872543747699446113496736606938579936391414,143572851384055723412567124454508998905,93547211872543747699446113496736606938579936391428,270824178864266266725855494,24339961177118580614623372737949959,6277679483434152564902678118150993337696828233344575353096,421287938689372797432368302430228009059089295522444847016850370828,766331816322898932928060880197703615789664238581494029,766331816322898932928060880197703615789633452255916302,766331816322898932928060880197704648861388755984363791,766331816322898932928060880197703615789673034674516241,6277844121960177633255305634915564896137151017523978088722,34683752310534458978580,34093276356190658507029,30256281531265033842966,34093528557769791254807,32322316867520503623960,34978215688367295082777,766335836210784820679378442590257816615016517569261850,276876482852898336198144283,301058836402119036642308380,308303683645916501410689309,280504588657459513487667486,3644649025913052998198540939551,2812710998254018736017188761888,2971207224918288568648252928289,30831778362528642248748757804822818,34156647478486546852598143961936163,51427510458054199634817656671881636852633719215224078609068325,28272154982345457308179373042266193817894618355348624418449456047221125417,85080734054259980406329507454762234154,279812310759717196690323006113727820075,34015257187777641686435041754174504939001337904390468877118559942007861550,343786037078264800621034541117584492584196548723470562037917590030003134935343,156867727846904408840717657774124085553,2377120541951351169263443685686,766338757117223152782361646199694621348031172199461181,93547211562161028175344414271512174780365220524351,2268149173217211279009762816321,51426750328292577811552060743270002817229719371480724085977450,51427363404333155871925061402506893156682946493275801124254086,766318296317645576768886027342830709793378824512516489,51427682172385122036568667468862206201264253716909190236516747,2694010198065413158121932992911,421295371513464269552703940815370462626620351227784981867258098064,6277754313779574769223852025636873746049047438185956028821,51428270698572435244237649093183123432932654261113442060906903,51427927359699039165771248098867681627508925012839053032599962,421300392557304500881981850832821769065447013362148433870160572835,51428098936341892136133807800590301876040310168682387587117532,421300392557304500881981845378998734393043534894629212815904649693,51427780177269757495885375479442181175786994129817520039178718,28272707680999393959421117593629786057103441388229157766769216275451654625,3451190793944258263937033896748837125865666309176960572697448910598639,6081660732503806475685111846809039847951226362515673821689,69998465299054190184973820542301094428060613312886628222325000137362426088073894794096928101055017471]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 94466990937221984605319092821194141319919135148182691455023026022916620720407314330075305325707493198557548334583553492115074111534079058273581417805439472585386745330640787472296301806320039106694360345657638714237680172661376680404791594993781157398342747201764733228527589484933726852605489531209209370980818031419009011846548979040920704316188827453099655577963927047729267081889676189584583008228254330767638127453635357834113059696023801735575948968820797881529149059172824112114536213924956573201745973616931644531903254934454345319901821190609515401382003662900145939216993092025560029177762947494934954241918524914561558846777302567441175117110731057590596197776766404820166446694361166809093514971163845676055933841438406999292327208241846823049965009709595616938880694898851417270351066078171623540810333087553024237724245421522490562309413516963022678354907814534710095688761284966034228202493726853671219857159398640189162537342252339799267645347032490865178258753758590290629523620653885700549510205763926985606109169921494217476676868885904010511592706432481889436885791753337584245976912190912710824834304913036884823872500379559869087379025618363196191737182811044215729612888456796808296879353377437390849947041807106804173741115281516263518456072488451301259170284337008793151678173310929066472230572753035443729498482469478905545815585627804244601728986250533556814093138231888343160040676099939447737683954322007787422938222531601169826720560312417961013684814797523371901812573869210253915283558311506109276296090180684594480268025862083282332975890165272342727145752871017977357841988730439472398331712568409369687113578156270349428133419081379843154322273446834684675088098603351630229456949236396442472488641825458041042854040118678524385125168888380869637382086146925921970733919982306139186510813322058956361755930373161561961891642772740710637814226677096227156852158603229093959814051082408268571325878873739261609043710969671900172820129196206211187234980609515896932966847483285734109419655191232908293098987672310705622211307653636552021807522817889195401349746157097574532136276432925000939396716146457385602904079707057820796088542075782909473792369486133904755270870621721178600309705529360574875517933832111805585486311618535918445876627707827498191966539945061551405236630543646559236683216920379509412659199995104207431084254210110163577993317388419300507244725944700656420060199976645044336082646148145218964960081427593947579099078330692355152173708282753306602911194875882156318563675677803989006632914948006265044495070917062372740663964933456120945379059992963951655989830811053601552820320047625695098509016655532417751778907184890160570864307867311378747237648366806457138610539064730164972516849982339468402661961264549213610575392894911408707375488527194710294500290380369172060911912385724345547642396826044654934489783535272264871961154231928126334572137196347218652441652716455905142236298522200641952616095975575035412747601772750937063415746615768151174643050505713220093097850422047004106825873319971874733183056211775682886797570394308256498903927479806743576331552)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277844108440172379899146460032995834477576924886375772760,93547211562161029392378130639611159832523335938649,766318296317645576768885997628641956215523221125378712,34387865826016434926234,309521759789248006552531612,45059722963003497715307870434045437492296693595669089686749785912689570463,309521759915375184396989096,10142274488417794773575698454852272,766338757518985062693887077780704740896631003446424283,766318296317645576768885997628641956215523219783201500,10214966463680302749065745340443648791373034207,41524357213085775087164056132331924967480861818683538594028573761142010593,51427927413588990644885183361443176612179649293647526692827878,5709671416650001093292444353842937426285736679,6277865060527645155724048145838481569484141209635526193906,766340949771441059048264383307953815321160487345238774,766318296317645576768885997628641956413697016146080504,6277679483434152564890714092573834905317566238454113383354,1897367391496576764358060035644604575152513921211286470558396790235325999858758598,51427927296841315156581671665723261041411744869861113625064447]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1129946042138757617219720459796185729400872392181506570355647129463062335173617352633351508793960315870444976633901162887400192199747842329572332769241663671398920115748569642673866775117185062877816486837159185763908927525003017004170237707469765814898457642889576012372704054323859214535740228753213031526966663945129275027869221732492311431398189683570152991978102933901333731798405582095454249377780186942789143677560652763774532110057255836137521000927057284170558196688196129513234254496535944170072394873455319816336584224953018344093443514659694834188922056532251978369456562812117026190620105006079914361054441480487199611528101372443734762737618071544577084808396597635552486394128583729480717752369333435599620169263576051500639147241773052383164049195106906141941818837982700126742399066381054847393388956111442566081024317816329637791507677643344467966900466210693088367949991369193079979572350664182491499073478156461385934551844711766172684839279741241400338822195794067579804137980619218654072581769601360753831131461314303700428608250679528675671574278831876664487686528241489858997104566587474822079864622532172709662665540804881601522723521656375608023853052326476596509180336515745105183237454120145529515075030523746855164158965254903833901196511496368688596551308224547723552482519520147086120517259529309084626069797908573567413717338471490847521342623432294834972916045961256973101940301329621781349229435160418778118842354769976583311072985258344623659097622484118573260874728798945357050473555628686750520670538444011523823870352093148258419078204116513584301699345963904058294655353717487794518785755946987928654053950205602512991674278849431218383944339827875837182293132873127978433714011303357167196802927211710717395787105277392438865608599574114143525381004789794744380405772770511427210776520667027892467137667107682421196460836386981879532630120005851983237924382873668118830633813819704915890036999083529669469823164073235982437133682648802281221415690504530981102466171148525871212546666533205709344873360221656276872337257472194828580667265415655814609008619954328602984412923362019206244580810391964893525034364010819213701906555267446833110792323581116065555125236650068024100370968406371127498900803198842875730545510260293840028598283385435136090841787719780107916456734232610468835645612856090657906295153417401946862019643566239278627356154083961183723538729392189716699097881790977750028555153017013621474512403264200561646542777362241814688239599721072216686008374167936942085922825993002591998036242972965257308088093383512957376062190490912177557575310813721911008760155636106301538250424712360972686511881042990422760243898914800296194465677940675582907080899900489864183026112022965699860215407280903270423953540957384517776885844412062392467887061732619580057277687451856035922094781136960553265156389)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766318296317645576768885997628641956215523217903465487,3451190793743341956564864873323502675483764540004561009465691700605968,421287938689372797432234481606872154835959679697201031248563287058,3783299521305122719464814523413,17525913505489836576761310844564502,309521760131561158234911767,51428246175653183530823084072072660092243859437619392514798618,3451291170324856624102725855681767113455107240669401338616682648450075,299838398282800382275400733,309521760077478384851760159,30107896884560523605024,766331816322898932928060880197703615789615838594348067,36454819997761696740390,309520579377813059704042536,309520579377813059704206378,430394269459054414750069803,2416735832134789414016915223596,766338759927525437819943475042016424128751063668634670,93547122446337720876817915319085814665900458783792,307095643360098187388531761,309521760077504773130826817,766340586804533987164877794050392985552567680008729913,272037975254912675455841600,2476113428853572333897469736274,28272977357815627448099477023019458547816993711781250084699751214677243312,766333278002964003490707009076483734228698019740267953,6277847120231990819729079269998977012578512688516589958584,6277847119135507894145259495091829762144826279360813872570,9367714309161590663776013419285736226524251146836870968764,251482546378121309395006909,2786652440900392300659080788673029155500877575070161830047036786198770808385091007,51427755765104927940747989109828715342302166919531803150398912,2971186667128732985179490137537,51428123608937181843806094955179877152438637319872917527082435,51428123567030448913691531761750714796714220610869207946245572,3644650234838872595242509940166,6277847115115664762194405619356151913776329508830516622792,23071475820449072309386785843391202235759104665798456239848779146497923895043753260491,2786652440900392300659080788673029155500877576399389905101223374086732867699488205,12550178799409282482008573534058491003150766990284411380854678666365063592153524599794740434318806,6277823156352699604074912227950930882083564073452263880151,51426750328292577856300568412289747507333079369654518605592026,3451278010506880157810921705086815654765812043298693170697815974491612,272037975092747905303885279,15879459185294083261562702769874759899877094881,696981374102783342633197795423546388788706,340167534289598669514047947836063129333603220748911425580850601685453904819686,6277847116212326213521865413699327810966079053156900943336,766338759124774833923031332162546362225474765532706282,766338759169392657873704783491864040751928213418817003,277154422952948692408208216586257217006,1238070616261937829774353151471,26566338107204776932849,6277847116211657076828375591279280348546253725933813642739,20609305219816967359658828420527607,307102578777296004768019961,6277823170968831047314963742106981124965259683135029523962,2535592584787124941607737538043,8544966781541036449951901381548472239843790904140300070231542188998455674765283759207619756832255]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5771693162436260098485518646113110287055647279651961934089821672678956003586591781705468573096755720086866295313654904258207495440710986503330317460664691239870583973854455225011345439553868133194537558855713786932835845465288269590939481734837460986632399931798268440501210516983081094361401653528426805364516518003796889210808639828078713361023518949534555656976789762403720829101874944893363764758117446078354977480169471176977410684041247976133943329160371231684218195051451714315793634861574380504936224613643772322876413164686206303296654413157712044727467061880891044709765107136547336976582917966998951395315156559955107923883051059024146717337783681717263206157519627253839489911117805010766356552148794495390331041834593170983894746175292748168693144090758317546790299031821181504029387816539733699279014049304025973634350405400496015374608245866664033603516300674964279413849516547874102139257245748088663178693099617113806657229973114417859369924873332540063027786154986466353307979770605427034883137201526930644912963411848866379023324529407542133846774349773002247056483915801240891740953243754526043958390909272812895419184626781559345278159575482593433954748817770664370869869069688129644633164242258905115164447497962068989182920466094906032602606443782596372619162358180661882679117554021036261587669545025209110126026552310464631023378767392868402545338476034871573085336942532881880501654725809946193388155948325285788621707133684145699492191079874149521556766631645893070360179252774758096452296986168649701108426044885173661296796302270978297493904629226671884087255078657947419286620599648661489109655219951326900746772300719516698748930797843264560543095536274862946406495126133346598838381772854068228955873667464395623729137858072782063548616344459444178152576581146348381806822534319251341971180068181043521090981225309533046190796749441741455217163544657610124844135219563697784105942814379253346474608995153808245549906638473347348052065361126650292030297393428095830110819304113318902144058725734856822891473896074540156510624700952941535795237913832276825151258104524520388626490812116580700469480122218838874154794421591635025324998062265098422877034074774343695765964287066614951207572011361258524341108377939592005970013186287600392823681496835769188412021191972697455076885236024391933321132984854177330524648321454093174646032110957969566498745580184459735507301540412362892040761837554147497432522572648320650264041122851587944430589158146919575791012877102200404315002327147988988744401413980616192768203087691111375861145797879003534252508135788804159244009459162023652331239488231757166676903201629099662764201867112881344675746424799670573607954422160078508855508317638060637157605845788260235062660634477276762224908025204166730226861052728856577206877568763466054304418490932088168514571117878965588609680677319454801289820650820234137631745899363738903939473782910353691271054360173821503604922458674059997002838826805670740491921314884530413364479205049260693622904942815642494564450193657)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272802098413223272217434979448424912459511015988816822477407137081079306,6277823172431001843117427965670775081757342905647214900748,32470161148235592414734,25680461931753281730064,2535573237251068084749324563985,3451190793743341956564864873323499352008166504562790879366459638822423,766338759124834723619609417332115916156382756737922598,28558900526093807769041019041920551,6277847121327715634313682907435192994186817282751431718467,1393962078722730698813126376347743590200901,6277847108903212237096121759764149863448463626410438440520,33507709397909322960942432741176905,297423793991242603572082336,6277847115116021595895653592266478146924666758247777842849,421292157171476153965323640128502045307384572156228915187348682402,421296577035843346936215538570363498985061110922981139845602883240,3451291181373977959973080691242996196928646027511824588743359012288169,85080734143406167983456963770077591210,6277739348002808500777969619904186731753449845407502579465,766325604004249084567623244617210294403481880943671050,20041249238009428816297507058792203,2290135962250780454682808404955775406626061336641339724417927410733621333174532003,85080896432375420562972393574148487076,93546810197790657734658332527475382497483678300069,2693845784153945568554172954535,3050424504739119251528302049194,3451282949229920286797906648176398977310848625436629123662069787015089,421292157171476153965323640128502045307399079266064290737445156786,340167534289598669514047947836063129333603220018705065768133334254556086548404,6277787238488460559804794373062843632105391256269002389432,3120133657903862943478965225498050330118295138881195177749113694899534983680669638,22828642208920856175521853105038262372428803805472418657327411570879479658391324473288,51428123608922930597155793926903458340861190379617497075431372,127330170293299360943304128653529195261735615249478959941379940630706955857368603056420859,1393965405687527211846639092315208832825343]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1135431551431834760677430305211172927421623684295714183892199052569317978467178923766719479383450917516546523013128939150834577708021374599613079859268331637214716159579508107622828458844010692763445376572865335473630111722889650596395618880078435891245290853021827422634343214643901530546088360038231513912356094883805913544748109108506489768655977386072721841890093439247186508547654509833841496183748406184006338997347692682387874102677975802706541111228234730524735365180462661751344329389128314530014556838989105453055846898757152738540511624276007731151824546149974173547376305024424821572341725584091943251645847088470548230244193641946711130157582041160420332948641824856656683824142931444732143578880244403390800526367167299917769548057655227478566583953743298299322325401806644573902771919158595448110977511656544442239998586869168265400778641650420365717472541509255058558129708091536942354588158780075075475759762771154673039137609286089589951155073740218714173762433194526443633211840247818505950504669883467377852350744152226277098564492944004130592409900787287870415738491282166509745245438672163008108191127392845554573146419509809314011122948227624717742412387990277353607114500190599356988734993132953594751707248043218937540486001599077505157508944528450852395141126468419135449326970436102534359613439435062511476788896963706363880071045603028131601755699209212921029698781672717523789338554430365292785540656751468303015262465567176136035942005623087855967269472939993916628258915977008633246317103904539132190386237581976911869696593422698419785265862763023318178124841085157881570593962854838057105364592298667137111701729321777457887273908450590408914688313087213724989023154667188624563984502544519275823484073030937201329406063499797344125832681029378956738452865506244413165673732291467271875206307740109737242804762575300485606764107319283622100070423445179571830184644307851015961901736352303595817972310234306894549995562196432007499518336514767617518668204505065245492160953885133179435201873488029205773682492610565990769098291056420323769896285114949910348878971017273953764976625039486972830774027047457270900036053074345495796109158082616701114814487524800770231025709481338244128255870163527072737941617293826965283044377798836678774729731893139390073157229184872324574349813688087490328452766560069977474233583700628406877320362593624128876337273408561164363023618587023585717029596421424084337838497340711262728325525829593994393995901216316813930624111408350358282413289107611945795269452954155940640065151817588623472152734243982657815883327682571289854483573675936737607664435213797719993235462776779269572414516103732366880775545100868462398760418776129910376520894215064000223377460795197722022785073459369495723526067393900319340667344087514838901276629428785329944417847676938521563491589420298860326118506451241625590451824455241501881235228531262216585481272)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51428246055913815261464206213977264615291766691682607073867871,51427657598579671868392910650962735306711566606232024110610669,189495695853701397662354274252805158265045526355270582470570302532657526411014032618961138,6277862067372291902034204860104646559483858238727565097248,3451282949229920280810865057040434810968997995794021621457438043289889,93547434618656216592106299154807701785007966927149,51428246112785228564146408281518999589044278271819102118754655,3451291176552305521926477575294431968889818211882803543835019389450635,2535534550739270567296854702476,51428246223531976634532907811321421472953340369267046495304078,766338758411036650036147665832012505854850819433445775,301051014225987457264695696,6277847119135150967884549101395778306890653404748906772887,5122811154697310933784165101015338695854165902755423195422636974553501,12668206321215385663096248485924098139199256991,83767923236483302265189660789448050607977193655224894522931638,421300192450175736243738037447006273846310090857558010415821896124,28272977357808596211330649308531306960218381016307408285722637223290747357,20771574454571847282528350584486367,231612230191650305661970322805526440543055966552449538351463557113524825897471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 24583093928254940202103567681621771117171823026894928157503658650564943346829342549693960571998414775567857774733891931720231506190647087923721316598409155512684155201128769119605749359377148168221662191485880296290539916246840810108567363945308678397247464141049392421332453910533500325482542510209150451325866273991783992468958361582269206431549743653222764977080784740632901229607228304682172259099614957234859126718161616221108646874675842411322897811727802991140105417767368327404939701027977998719682129485698734340476204718304480839837508283802010235073014121232871818024818533740108236187379551761229444366370908150730672717225669908560045116299200272393727606962323114383486607420905755907086495474788638406523884927519976722292898574285296222996744446090799684875549771256928732723759007490859237432655399096193721628136030905222743036152184697982899186587972634289350152373905551120409011454217735875433021124942024222257258027297421950555579621000752122043348409234490736549314400772476508100301328538389498307207473513128020569952089762878115386580725702608824339347792933121335616044031769645406582703967904304574143929757099966357116491723644856287975546772581392466247274193084014444946171464473757256948052980755988507481310648568135634931707624966663686252444643669065122096054197968755123111417846623200253728480207397700607594119408337545156625462359404935267588108209190635552250932976891497859989201868485268139335541108152301150571814239883435325002218194810657225719371776191291835149843497288274770592628104506890689663466834989189292380357655700644129655274823439469940637663604435804952406910602996545110880993107462744170088924765241395564721548043130280852950395950007958968110308774121516982403965260300330526464759812704354886614264717426487096494189395691707053504832755358979526175941983667690603707194284216590116956978974663959335824647059044628715282089599111507846152698684253517256721942356161076556798943998155057635417613786709049942798226738726988337722830915235295169351137145533234151910356281468265303260990254077377520255040669259132205345962566006531231492333843361296816512302117776509119007709242159920714333522323656491497177890196608056239963048948695383552696359551138327513732448246908662546229319437933662704687958268229106011715086962135151274621478956369292618462294241759544181655197703824753470830198066731130313508505868171057608111463106596787650192221198664391279171944951489147107913238552667058581611776915369692964287867016602991914528136943255527967819002119570555796037309646358201873861155938748480412267274151901457665655841644376194903596385771561238641496187726446656517426211641733788784615183171189299790645183673137579813578871679376379349614660333604987013092477877685668004687229776383443298456981461000655151198417510690562250602034537897719221647693266210036744)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272977359456712042973776209928649663766684970953765260671398217507420711,3451291181573521019618046613894405270718819482630730431192888507120192,3451291181573521019618046613763726205725315559047642179216026823834185,168827615317270845112273142540041370188,5662010088040323729677505402755731309326908791206234645044709179537997,766340584396031726322534772961992988218094860192463438,20609364656658136312720279869864528,766338027704928367997782801058643041910812797757209171,285340734711847585266711124,1350391977565127659807159071888437884631639,51428123608937181843806094955179867231993361562225909888203353,51428197159743677346835455196038926666847032022295921588353632,103777946183396440812427941161136436479304009693810,766338759660052608384344372728973154699943432881453684,83085512767594247349213178063123266170,25680894486225792449149,3763492480381408793662777604735,766338758411036650036147665832012505854850819433446016,2416744297419774144188091251408,93547211872543747699446113493932647734586429422289,10304702155311216668300309454011092,2387028893689268060276178303702,85080896432379053391773967959612078809,2535592584786602458077848976090,85080896432389933723465926091082087151,377257187873426513360660528971658474817854426920018512465207492155078788004594,3120180705397129843933391895936137186876793020372252180064425387216163795100252916,6277823156352699604074910767488680352318211001186991750106,421299188261125401352293761414619846743194571722286522243216063452,51426750328292577856300556448182991167494274038012666023001063,51427927296841315156587130140650240794295426844545929817373694,279557612579440973472022510370578052566657878007787828961543226216357384961023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 14993237977777817500814737288408314304830209537354700927366028164522155311170005827148253961206805462092050388210406693041767366161247867535169561682025865972862617815007012778364845286129611396643695914345691276934796844464027505040776697169562594085625927177111897204147002796105722113710526405656606341928814493105423484941373990337916278030604620156786609256509886598925516307801814689270641493351163301557144182446594471173147586458438779624234271392130339237888612962236158696415057730721220036642763103823069251662142912757267718647449816299192846748905574762171344323245710937993445023403778592162150983523890150191178068103473640281922995863269855252744784331166603622869614806612185162453516012929088968915264172557575716260820180849572116773538526358852432046259720371047478426001855804887639496109783819521572251493395191854416925843783516133797113580985311511485033005390756939819075890421035380919293204842961673164184611750543115529825569706857756228343596413228364609407644171997692023074324700732015533001888125133589526910250086345982531358302039471745612646883805700057615847755905154210167292484908230651947988453349599734759284814160706810046505329582870152561418214640288342585014191642623982941798061250574597415053476119438247952877168265500993860964963202044930374380208799779571150425356604989525348667343832531938197931928334235503539700691777307112450975662543968937388458519106877138754329314015244924828188808780813224954259785051367791236279700505230749225046073646244260827423956006601872028877529966903148255322419617230364244439232518430178062662280327198568425858624401818408243772204079575180598977153535006802774150493651364683116505123059278362742983155532205650511631737466675399772066295365250243499983299831391336831203183560942495323957648404130085872349593700283981404739638928699444802938899713368050138454354598768425073602059210307867849909553393148649051101740721236942191776299344286862086621678293707498638250250658507032653881567170796900748009298372135151873353196311854670124953078533410887268463023189313857399837648114025931865420079450187902221072710750941123164873178317319183042664237320385934487439069349511215341494297098853164165634169611437101598383463886362510066527764829189668149027712402139891646339700335123160472405599890395724586348295719546644263453497565623221398050647641173888131339201523207792440185542822894097148704651460616286099680758481375001243682237041526476528858762892854042898466259232509301252314047338485864345243184854032571657482975012693244969860134049627861397108462375261559348589011235615897547747645968646647167981502541525610186262769355898828785078118254531172182772055091170822593468994025737841359265612521131693023398487002341911226422217532952751567210218873757060736769265588752094398567536321442235527410658810594542138977029099345186930767716486714468325746033225301212616148525053)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4165733048013463221073486065426141806940106719848332114479526269697025,380875690662092644467647122253179971938268449570577237964655885859049788161046,93547211611204231285874880170404290167990785948695,51427755753133402653999342206187927064222811590807503747431451,28272586361239391757016125165865685432989839141038613423484774353334615141,3451228645169121614622988529744462627024696945619349125322937683688604,51426750328292577856300568412289668275542606946739540790262963,93544713905962594820381039926145071883334240189742,6277862084181568032528373434729204078585250845556016069935,421296978868443102110614927148750681494335677541218204021223603505,51427853865776745194068038367258511679472859752561532721708338,51427853865776745863112173724212729650422563518773621718531379,766318296317645576770103130375374838169144476037823796,6277865077336965686258127141635960798994993739006183488821,766318296317645576770103070954252952470891280879861047,6277775271713589344927560738338578036351603342508842302777,766338758946254534800882621213153265517131801708739898,6277775271713232511224983212646514552459942898892133907771,766318296317645576770102942204860908740878086435519804,6277799216956058540738395062026791330598931292478906318141,6277811189577471555495100986612940942389428313878298377534,37192905946661630950719,2486064103472998382193293573440,275661653210269060995628353,93547479220146613653362514760778200875048619130178,30993245275525609444835444854242627,6277679483799617198996263376267761659135285037857761934660,6277793237952860220014556690732333647656531795660487015749,51427535058802432799437158509762282802936925344661000399109446,766340949771441059048264512053717900622362706214403399,766329988509161077276377984417472528499715286720331080,3451281303725362959604822857322744585734602883305241066292069857148233,2258260159865171616771486301514,51427780294009393208564095043167350688422386442733336956517707,421289545725502758811384060313709173550002415164135523478531751244,51427535064795685638721858651586003762989007754881664067321165,6277811196886094801188943144302263249725779549277884529998,28272734691963934172241675672627662436933177852580223592990404295736966479,6277799218782935587402023709702169208980020729455278046544,766329988509161077276377924996350642801462091562368338,421299790911919891563710737485048536974804114200342963363068525907,51427534977983218953668038143917777701567771004493799929691476,51426946499695160987712326975923870089532333960206233006521686,4129911850349087022102288153943,6277799224264503380470648974730981352189101340986444627289,3451274722511411941368193874199474737648237808307482372916087725243738,308304569143675232312933723,340167534289598669514047947836063129333603219775316150524313577421755552382300,696981373372537377202736574239068621421924,499305107032317927720140136,421299188236497718009551566490929058491528575103257043149291011433,33832327020623619624602995055181162,18580935525779334989997342729715054,51427535058807913430577149395705507003350396223351308438748527,766318296317645576769940811677423739107499702869572979,28272154982345457308179373042400014622639089414255338768722718145072872828,1897312203697143695512415633107688814908741556644289059648156818936319904519568766,93547211807209533250625928508964723107686932823495,766340586893736967959000286612908637976070709723282907,51428049917438133535940650387801685759265761871765323540872668,6277862067372291902034206401597519639098579321068911869419,51428246055913815261464206213977264615291618036813326512307698,127330170293292122060451790064281871925839667070598360739470995277772730459538388201258486,1043088753646266852119114050749948011679270341784103498094774955282662503997555030169106398719]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7499291473892227521412645896872121776758009769502827492172668791714964755159821997648100537566455769317317287272771260454051527799014610833494310827545159325289378761246083876365434782759298992851451169277750169427708544231948177211319209632364622423889150968233484369890224662534377709830661473684281409614663041875561725688738820449352941533698824803456031485598757755887215675269405495050674510134411440346569005862521061593590690454373400251091307412776030924539861669313634840661710654093463292258905838695201141568717006723611270882191608410726104562142280267013907318657460070360271296329873532811283824645871217053412254610504721309799572420945909471747681582417573117873589235295493808812541572399254768914455956993802649988947576759698558944992291842679691583101552501678738780609471673720325829021664816472468999818944568436268364833708548022676823471954412266685896054733942047747020091240572370366460511918921609062080252128355549389872555002419464570210346053462507012014400217688880733865540703235562796735920111051345111840003520052864264535873073331378659349233143091900793566449401490234967363952596912909502720976643832930836657527649629094971620761967730907061063825409340419089104053211361913701325063254023452518240205457210054692245700144093131670385265762189188979464609296139919994934383690311947699094830168333206553489230155587854543809503081799250246910328426027609781972588809092629421251072907427040237743028380506318194782502671515071948818472667281692314203123701281138803917521832067731922402648194373970287424796685801564252794773405533204478999961081915542253767016228670137585076657491402281518760943877559097100576357921628269577502965814549739566447880359939964786246630045944553468200927493304139740789053451675023231684620595752408404357604373240899334309092759897598127862936612749664609381858050600191881897366632320705107500986554948026039975521369115914268838876869430279974161498053287580392687988309651817105856496462772896659714481152123568672837932494878611391894438658217785894995056973647504456795250074594867984829396838134319025950636748968553287307449194401186292634576085223054936554587783996394628278074381290328367396728795352901772237956770425238040582103653303066382337380013457039548651744310652093578285464870047989673433930333466719361646021353929100063990657395488371349916037048295776074158205309097267023095521811713762044481456499951116789886266165480067377148678822787157660625482247348482957705097727585190517624051148553117498221706010298122759669528503049704746975826776223642643790104002598224129667401055551608891182683057477593067073720018748171997562673915321583154638059920613069496545026057988977805886084654175407425339671288196535088649137516927901673022504990511525813781933911060819554973600869258680052811762288916375097721733762557497225480401057643719670525047278685051277783176668734515466234134843599051594944648951207074773139830611740687367103414631861473344268696564666863328683362619293047100051159355546899699011978940225736105198389038418429065741194881630446743820803750494920)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1241469718678251212529507054290117365939905,46493614582774981014117080353171383293245660159759236983867072762522386114,33502422119275002511057,51426750328292577811650064060813467740910842921889351265435365,11419032459223949563032376618012030057998728938,51428123564025600342962837706331059425745912250579641023872754,3451254976456405306862330891836380000171874014545668769516111157542644,51426750328292577811682731168037877833403326884215995153268470,18214418176819907183565467792103588457659197813639620108336406236760047937563396292343,25680462072491843960572,36602375751213969358591,46493614582774981014117080353171383293245660040916993655336548128625803009,3451282953449383283088872450763887551928825147706048623309063128366850,231611126100992300281441079198614152019328132203335022405396187737257497345795,6277772272711694291358910425708523261391423166464849100549,295011698492808666714128134,26045802148604877500709548603985899048965318762507954077340302210720952294480261365512,81851050307128159093812135765435429855321888997131,93544713905962594820539496251173924993620385742606,766327430881295748196270939800920378185345430998236943,93544713905962594820361229257411205816840300019472,51427510458054199634812206170699850843838413882938188714753809,6277679483434152564898689460548521429930281804638194515730,51427510458054199634812202183015863489090795153463025603460883,766327430881295748196270939800920378275417423545646868,11419032459223949563032376617993839733602270997,766328527007523746373459592564544915487682165495054102,301051014280030657893318423,233350578031698462420909848,2228535091959916952034807562009,93547122517116453196373115719467733029321908338458,2535602258997640941664203489051,287751944694438015379029788,6277679483434152564886726164920226445360307700473249971997,372361697308262978403548958,51427265279721210200845170914123784809426672914797307487862559,6277700436983260815200768408826528024645068975502187577120,459410260233473153438727969,6277775275732718847587543763398711326321381646562656796450,4090296557361977900505666109219,2179035628555872946535811694372,93544713905962594820489978649602545848826310606629,10385831793732907764429124641898278,28272707732015057555320879302013833528860163891276051760198557311865470760,421294366539635535782165937692318313088259106972857349714534121257,508512334962580959603697029470964332623866478843954511944620982058,51427240783737799128040568499944662261360681733937525135523627,5068891261363009654194831070841297440340310052192309618035897892880172,46051902816580384931721255977985653664288870473630236176268583671593451309,41524357213085775087164056132331908631267819997077006242208078819184361262,696982702843971594964000974377687752785711,766335103764891735436591657713604405600165721231081267,628634167647029000681009779797651081776594799659805507844953620277,6277769288691841340918901138205474032743116540818471272246,6277772283674071641271706267106617476586094570738234965815,6277817185024213573115689489305340953754961452626215354168,6277817185024213573115689489305362714862904752482903572281,34092880057020468805434,51428074524179985673474075996015988529038963375659599188999996,421287938689372797432234481608203249160086402553140872772506631998,2268180606174235228270086078271,1257898212319074416781253984065,28272154982345457308179373042400014622639738708873526606649215702927163203,766318296317645576768399190056158201670072123578400580,766318296317645576768399190056158202246629632905068357,766318296317645576768399190056158201670098511857467206,766318296317645576768399190056158202282667226017054535,766318296317645576768399190053736217635880390498205512,766318296317645576768399190053728543574164147775520585,766318296317645576768399190053728838938231112246738762,766318296317645576768399190056158202246620836812046155,766318296317645576768399190053735332192156055809834828,628634167647029000681009779797651162926043880491866435021580287821,421287938689372797432234481608203249160081568178298212336630775630,76737569292850219809693576635455454318430653782318524989718351,5149771101364461573578832116102358326690151479873245176045305701613392,467374721029550808549822799907030569702118720625349330592932085585,421287938689372797432234481608203249160081571572535183685851037522,628634167647029000681009877800968706390959096920205519479292837715,628634167647029000681009779797651162926043880049198653433428328276,51426750328292577811552060743188873188488880466007389255778133,3451190793743341956564864873339845535071490587151604399443548845129558,421287938689372797432234481608203249080866710046822181577610248023,628634167647029000681009779797651162926043881819905940524450463576,579269030927392819416360704320930647776561802161567706892901039961,2015940294936815703919792312455201343677259684477738784735993746931204986962591578,82964454214353807127418679743277459403200943540092689890164571,3486193907448908450642180620130,22828256795856013726999189820809454841863189105863802346007852523051011915501903036259,421294166334498901757903814237911210383563727553673468195053682532,51427535046826888204730886713368272970737815571055941635555175,76335834877578501201026726541727071279009065745349948958752644,421294366735806938730806732059447709423856977978816762762748510106,51426750328292577811682739808263516658842445099013184244432835,51427534977982853489033943891936272601113199600901482538090436,231609469385273452290049478683002248205273177273116362706189567225718924656584,231605493615373986269193911239633999941811610241455315904973821375067957510143]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 22499107255533069447783482676752883603168067130981665172675447110138907856574488198497266770822421911543616463041256264773510482449586253445256998373944788299960449563726691091295199688771837215069549804382718716176331434691083441286301619129836197976389057160112373716430989471381398154602432874534003495237691492999599944897017853764903662218539295880512810527475335865475079641603607946276313938221534749097226426442941583456083696130602907407016778385662187357976470278400917874105461052313613264320683440710010613980703307264380667362046609417924079668677441565335954238262624358779210860687759572364056466633733082812240456925807138481102270940325715159130571697627750426999728284934743747400616964772732145364963980795678769086451544463084079273088568163636934633042900001055219478884568380335550563873197565894702249377693561296125805819900191924314870531253615072017706338393114502186422664185595547100093983304633503197108440681452579538602356206396983428550599898506447635374720181505074927967739175033541933675826226030503399105924686494599427336318069243975149887289066722199370751505016101464051402127675075699180171552433529282248548056149531080508763723616969926082972750448803181690006951678050881320308935371038311285388356197509405836918359919434825366338481472414986653177717640011504988824297595416055746520396824626238917945868720221209707580629243214157060973009816096493501058748161195259712051676249089272347645827362620370396241523950443549227947053030383026462383481554750653712934648698535272283970376309770110697917723693316338831067227815241801379122298596743426452288049966326178666674833980845258801959160178435497704250779034274792810241825659962508829502917192305714848524689280188985958515409237696926483495657495571610397054362595768961612193448101441287117455759249400134810197124992962622506530404370934220599840877640636139867357168370240700421518757575137641605157910885908522049743254060281581274193303205833732086471541174470776874284343813317150999770789371392467121240284305076709228685972933321447222993626859670661017305671775797060481751168201351871721177810242232531045643736008359441723077152151276342458336914756575762317500521809652042579506906041934601324059873218262969646285333434492783163157506785065597495082715019908404102366106207213347009558422613430725877851045490868746405755684944302964309771832870101836959835682083260592848310804184082390937513064754019153022084889674095001493227214119814340437791001605936748815840422967558287064169975642573995397516815236554599591175437555408845065757092336873617230904116658144761999104853677555020403082464641638125234617493844545396567846788212451353763733138036126388111648491503516634429128032811059669979199212112203455175859800942942360847341112741598481848345181205118483628183003962752969983718443263104477729478065938713622691496925010169475989178618917781137141884191215879972586430496290542400317875242197199549455301875653751172696831437638135801486108132929951638304649749343454885349984775292838786857090806664423118144904500084320381597012363119540378311653222009544980868550338977264617274887960581304991545884693796712371163202551966904032301510865641285383618793478562825810654797821)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28272586392509000689626247294988166553298027452979803171548962136636801028,421294367103668731377974170380502917620878062117627573784082661382,6277679483434152564902677144535877386474758812650408001898,346499914169764398951274486078725749305220617476074990669933974202151749828972,3149776437718506891992997925917501921271052587724620408459767119972159850134520174,467374721029550808549822799907030569702118720625349334992052339055,2816295215745145246687514960835253259911325588156567437602715821328562954300440949,679644808923986387987813824456928947431059607066957652553135571320,696982703574019445251869830145030343934332,28272154982345457308179373042400014623303297763952095713427410363288699262,28272869486759952858020679869929967095542031838686448633872108870704054656,766338759124660496389127606368409045497286162673058178,6277679483434152564902677144535878595696897268362051862923,3763491271455481086051918692749,6277790243336005328994477291322690290107340627212568904081,16876985321176862428486895385624981,766338757518990508541310535124337532967759634320081307,231612009632352951382539434886614810151238475468326545885348843663116548719026,28272950358366003133567008566329849539574328894192995594388998891101766130,51426750331286464094177393566799657612117842904400015421522425,51427780177269757495885374814422614319418538623829216326337020,1350391981135010014624435854754588960670207]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5368998202534356855564552644271565464109290990559493964630170867405193595772687161817538243063766539756968951929682134756413975106388030924187096760963258973287531112279053384036329397263722150434011039641430788563616009878289377535603242269149509360877218040653766853895778302801285097954495332771284799229872534072930511593169995957290233621700087022672794036057379333595884076404945725566799292194633852200616384069446361877383657493491510207453935044634870652339757205021255110206180426194413408491255033006853072683726356095338724725554319116274076528733803238240714441193627261555744986409993417956438524817711911017050309652173674980231788712169958286496074967428027712912101396482593950986385872494355937595603279375266454638310041886892741890338149525112275834570435379808694077774426447740240749417271690493759678767570621199104390674560709391442903857307108080713141568184074644830424732776964448362529437913229210075046052932692650898893025574220473247540765496273244091551815262823591275253296793660050198543500384411464264468380870271728634901148773783280957232271068169130105726232203665067327890129793326720144288979145834641634275482888522786903606396349968577603967815795800024283065216362326957221699255667191737471836785087740922136068744584889400254885397522936739161921781982633783493919126942984784094435023553842888763534070394743843308245973095485083340115120435228746513810231970748088774245030517380639303027986785071141132582698237923462441060837975496391386346903201901146648939423820629554983442539253433820756613824885019414771559272436625216117008195033165032055927043517666609252343829839549293393820794973480227662747236182444482512337745002496601699019834324140696456963198517765257630893060570808359420937300219045318442429753626700326735468717393562991460128609540020584055039831145230251177151700546502336477167083653702107381963303275341814077866229030372482204484739402950519223120475716495436229348223365602821827484204516936357471301715011504136437634444091684583107725116263807207243728485219380307928142789799172617814442833946558537182705196132976099064422174357617813983203477139409879954439312633775844434005865906181541269375653652948423998659704904641821614087284500203150360306072586593522902280095885055347624949222087564853876407905439819335263027147993118569989957746038696183928077121698834365394528866018767329901311558907989552405392118867919656831289298600266027048984521538092846617071302738637714698656474778594849074664604639144008473480100184366738983749302940719299311459625235169391013597823063182290233562143511883012319881607356033592758004589766050839840849986091157204725080357912222657400462368639002491742548089102945248419141195575721479207468257700999170749588206938341250855259522445867720736270614719140828185496195406237167078215956387644838978869392661633414692515873405)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93544713905962594820489978649602185347525094687421,3451243452299730439088882511154157852207213744715294529519581993386686,51428123552052978929948081000406473253164087990648157036626632,2831116603167521719701732046916365312205758003394101708285513827066311704453071563,93544713905962594820361229254605661231445929902799,51427534977982853489033927940956855059270344303725566457823963,421294367054589957569863872109571306115229611091446199239922434781,42076496920829020190158836601314087003676950417570189588563057259290837735,28272572899366608312229494294992280028219630658851413681246710202993754860,6277847113287717154534677856494904220225410076404276282208,766318296317645576768399190053738578819139417506857980,421287938689372797432234481606873615327928025436258474607644525566,139579116047408908759965054062364369038928023012351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 512241143806705642636881221550296117026520085640530811145336542848669542789541925742912164591967279075613762448304600321143966470115855984467369120845975768238765087240943839263840096171937720147075539949718340710240442002188337994710079762719854217319638294369103456151380879599965084097597660999540377993441437252922361661833475041705097641442648920303729926828567415709174495682851331371989500821212575430503350191042018268953935448532339151981577117484276057674938793136946077523823565472992075268300815370785931750273112210379943059584973949013010016449966870890842921053656072963220180655255352030349169845944745233590179878583369199811528446681831441485475179033341004029319460393842877740854903213841699944949013754830098438088995730849619462865826172059890801937580983023939214647031427834012383130830829159454894173624955918176250259009725285885500365162496624933942875765624239017696048130662918127704906846148147171832460902778037804896278750850547886888827351544146343813820443331808416749823271778256932507671708749261879363379104284562556699371235101668506094684075650130602383223720340927633190803440003437654619284563663565187789280158589347795063837335913076103261363175817417439336690214006975204637561633146293962439661068089942416295177388184425807883825399935731072918739492226359699469420251174532658504957239449711831696256103512202994008081344512462256616884359692049497824995337428891962178132480818080236733304593337165475955074811019241081980739955116926365580565826015921381199713025287880094260783748217001007529803811834064909076545095829227539836766947572482972849476331046011819653066157694809520746115523385444722370446381105565608263294356631744974790246626776561156487339829208915658256125618407073968294231899822539043499941093022118976219293324574603915853714921394278399240095997629947913885170455504612865535093888745882155559293061048721485865799137850790532224236573501865867942268772266174548330489990037728750427927061382744602680374509826477929962987507893950167963846187950986460711305022358357866327496184511566717954973525994731027953381078324621448737323323170740689161247540675023263064622458608065030695754043794142911089003675588792639393469979543697011363385382358916701581013006666304226166942642272134904362718834010021845109940312930740134901988881079238783551466831497651867152676179682692374068222015853344412899840964289722782588565659393620657316184522575224462367118303345872956316960505734067385302163391655711463230446028313723308174151269240495718533852705452633294463868079001176628777767923122039067990386266990600956841230636121937901871902997014037445990966837555929895996077466505246010689712741490697338390251484249293648550706244336369582350576318560318441633992498643792521404550817637536708138039813916221278668420566531344002884378)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93544713905962594820361229254606760109755008304286,766329988509161077276377796246955646151089087885100378,6277679483434152564886726164920236116766864643896269096290,256941970460348308124564638440863757183353793743122364889132262287314114069864,766318296317645576768399190053739611836807545241748940,766318296317645576769940682928028742457126699192305142,1897340247535494590757199731060053485835391451921553376259374446184893205564900863]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 15016681731630378702446452488373604601501073802307078294249679235446540669363399162158314756678127520220541791579588303845545698572288000486968401431874759544675291472534277729955549042245319038412946853037909395582573848438408402894483431979619745916611095102102074566249137456586673602443467541507355757150456078885933303575981119348105492684012724781999900404578572486669438152083250825726105616199480207896564630510707070945421299086098003893751746790826334356695460939766918963025349837541978775389385563899590976664432150519808135797778703356687227547790672747144436870154397384774368696469901830374002384726757603926171870958812438743089535218687369317230863430578734735673456553219565133313212096825204366864126727709325053664271775140419141318816916049375213677900039758700193576541806635193963682086520505403604726679276766610224102182503449496940980382165336950666737662913089675975319473442275526615688034245534530927815970182678557107030737219958534918734177166157570330092980713866810287586590689013230801547281900862263572554716353341601846064488390760231368009518449886558520202379232541792592984289815174791233072023871643480804515602166614969412539058335125221141109447241057100622680229863215430412059203970806887392693490268440660537342897533926002648431146263632467033131310274253949735312588758179888343126746103660452284209759496454002686623125103680754266890420070834926100653175734013883969080359483580462628270612513589637936533231786644145681081350704757186050276206677024087615578138451969413274040587297303546795824506118322125378096181301162482032873803788223855705465283718435933741762787564312289618607427888898907959897591813172298194587218683788340704696449836639096008867369339882502933274933013748090196843715048372400684199144142817037201968202294343853368187629824510925150035483073046363903356648506768096562987826632617565305657892285704970670444655242159624827242823154127452680282921383165511176936447556263220314570349193721877402246052255516773659235578678388470396228618836587448370651559502252593894231286396133483167438639988940291739152240793006196671557309887068264658073378308604794731312398519966237284834509135705554757516884642358808038066545822743546577602859892469452874240276688239371710389507597507874054978676206645534660200040100511554613255446585382937959408209877032804893453771120717098994500852001880607054538553995648785637580457638992315369160018094813302812469916107490265083256378983936298288422346229771389732838851426468515019635328256455685009596423092352227656124917569803492953602924954954494977961826928736300342167963748763883968672711384629727822392763728079257840611667242703333445605627092103767743212421538791617860957450380355558462682832776)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393924860745111030643600661376201139177313]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 354 s27 17920 (Replay.Compact.unpack 354 17920 18224155502447832023169427614150217119484774600122703235277991180424152660974637359614049638620677246760051482552861330936358949454953763499770049978864463797598005786173003257877807314535179381043426832773415949977927354825383977224712707408005341366358655660462247339694332018203545423607913027414166130034274811736001051774231395826467768495302345879464544515573674810975601831161990051696664412596325788825242409902525463931018135787398320874900758126516995423164998549778454546307482663034023497469628112772576608653639644666300142014074061706864994790579807510400557619194718793104509732659034297340312919022883972564588919846536246071192633563731370893599161664558329263123643027084803453806694001902169416110605162919906457188541055390773360914681859726247518018001897561348239857912132349583869700305521403332786511747654349510899480513472273546206401990024741613996602648052045639139864321613290905137209565465709523629594289575137439597589157872955806780147619621390439364596828243492676460394850246851620328873573980347210455977495347400487623445138712447786020164100196577977655710205173689788554377929343702725152513307550254365016661722155078669561975622380123318115795214161584372194117355382042495580389870133164841542552503706308226474336043685783950341587622986690517016889985114580613671042685689122880409184370136681509887804519662774492774496998079321830070268468769945620597266240629426184382033164396572215456975967327284456542362529794796168508157809391628318741474438180967321553127122223221142263690477413237547196260851402471960071680992631278294374236886803867528620900930296911944192116924717481313290076387788735127729524755510787586840168444526111038335607088961991996340706955122770568445563015819300262040621721546124921591839901201738475783076792370283919989667011200028215175002311638002871109025540946872126280505838553913320363949583126226749496834700488395151877633534653531834390328441014653560)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437118245590045127195075136792950611120380523358949090525184 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18273
  rw [show get s28 18273 = 115792089237316195437118245590045127195075136792950611120380523358949090525184 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437118245590045127195075136792950611120380523358949090525184 : Nat).testBit i → i=24 ∨ i=45 ∨ i=125 ∨ i=153 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437118245590045127195075136792950611120380523358949090525184 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437118245590045127195075136792950611120380523358949090525184 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437118245590045127195075136792950611120380523358949090525184 : Nat).testBit i.val → i.val=24 ∨ i.val=45 ∨ i.val=125 ∨ i.val=153 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
