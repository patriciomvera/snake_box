import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 46730922074131) (leaf 29139004465171)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657363)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 120407194837147))))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 18143888236565)))) (.fork (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)) (.fork (leaf 103914654638235) (.fork (leaf 86322065875085) (leaf 103914386186381)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 103914654638221) (.fork (leaf 121508719763613) (leaf 121506572181645)))) (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 8117288054694580748428) (.fork (leaf 1302559) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 106113677910169)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 1335331))))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428711542787) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528894275619)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125905692565667) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 103915728511147) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (leaf 103915728511117)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 8707655931444491223180)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510351)) (.fork (leaf 131404458762415) (.fork (leaf 96218744414351) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 1466419)))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878437923)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103915996881045) (.fork (leaf 9002839869819446395028) (leaf 1499191)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 101717107957927)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 32439015923739))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026781) (leaf 68723839311931)))))) (.fork (.fork (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (.fork (leaf 68723839311925) (leaf 68723839311901)))) (.fork (.fork (leaf 68723570810909) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 9298023808194401697964)))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038)))) (.fork (.fork (leaf 1581121) (leaf 35738356260913)) (.fork (leaf 35738356228145) (.fork (leaf 35738356162593) (leaf 70922862583857)))))) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 141300197744829)) (.fork (leaf 141300197728441) (.fork (leaf 141300197728433) (leaf 141300197728417))))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412670172896167502018)))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5302198343))))) (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839118407) (leaf 6912860231)))) (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 5167996939))))) (.fork (.fork (.fork (leaf 7181393995) (leaf 6107521035)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62128917192781)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076883) (.fork (leaf 51132995624981) (leaf 51133264076869))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 119311307415701) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 48934106587207) (leaf 52232775721031)))) (.fork (.fork (leaf 65426915254343) (leaf 48934106488855)) (.fork (leaf 52232641470535) (.fork (leaf 65427317907527) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890977949) (.fork (leaf 121510733455517) (leaf 123709890928797)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862875) (leaf 123710025195679)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332689952801) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490653) (leaf 123710025179345)))))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (.fork (leaf 8302034753247350751392) (leaf 1859683))))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 1876069)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930430971973) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (leaf 61029808365639) (leaf 56631493189671)) (.fork (leaf 65428391780423) (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165)))))) (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192058031)) (.fork (leaf 131407411994799) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129856716849) (.fork (leaf 62129722695761) (leaf 62129722695729)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347121) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))))) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 113039213253971785714155574) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956283609)))))) (.fork (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (leaf 68727329366109) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224522429)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358887647) (leaf 141304358887615))))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089857)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969569)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904033) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224555201) (leaf 141303956250849)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700928) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3391749) (leaf 3416479)))) (.fork (.fork (leaf 3424517) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3227913)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149)))) (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3408145))))) (.fork (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3178773) (.fork (leaf 3227925) (leaf 3277077)))) (.fork (.fork (leaf 3293461) (leaf 3326229)) (.fork (leaf 3211543) (.fork (leaf 3424537) (leaf 3244315)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3359011) (.fork (leaf 3178789) (leaf 3195173))))) (.fork (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3211559) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3408175)))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3326265))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3227973) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (.fork (leaf 3424585) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (leaf 3457357) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3227987) (leaf 3277139)))))) (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841)))) (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3195229) (.fork (leaf 3277149) (leaf 3293533))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3228003) (.fork (leaf 3391845) (leaf 3424613)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408231) (leaf 3424615)) (.fork (leaf 3539303) (.fork (leaf 3211625) (leaf 3457387)))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3424627)))) (.fork (.fork (leaf 3539315) (leaf 3228023)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 647175)))))) (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 15301640199)))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 647179)) (.fork (leaf 1695755) (.fork (leaf 1138767) (leaf 1695883))))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 105562780467216)))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 102264782405656) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (.fork (leaf 105563719991326) (leaf 10603847710))))) (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 102266124582956) (leaf 105564659515436)))))) (.fork (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (.fork (leaf 102266258800686) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 125356003328046) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (.fork (leaf 105565196386356) (leaf 12080242740)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (leaf 105565599039546)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146))))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 12885549120)))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 14227767375)) (.fork (leaf 14228774996) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 17047347326) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 3, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [23, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 0 [30, 27, 23] (by decide)),⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 63] (by decide)),⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 45] (by decide)),⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 58] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [40, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 1 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 4 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 2 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 50 2 (by decide))⟩,⟨(m.bitC 50 5 (by decide)),⟨(m.bitC 51 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 5 (by decide)),(m.bitC 58 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,5100507140,9395474437,5100638214,9395605511,36243148808,37316890633,39464374282,43759341579,39464439820,43759407117,39464570894,43759538191,43759800336,28589718409234,46181904453651,81366276542484,151735020720149,46182978195478,81367350284311,81369497767960,151738241945625,151742536912922,327691245096987,362875617185820,433244361363485,327692318838814,362876690927647,433245435105312,362878838411297,433247582588962,433251877556259,50583172648998,59379265671207,59379802542120,332092513292329,340888606314538,464033908625451,340889143185452,464034445496365,464035519238190,94567933251631,94568470122544,217714846175281,367281180872754,376077273894963,376077810765876,21208797237,23356280886,27651248183,19596021816,23356477497,27651444794,27651706939,23354118204,27649085501,57720213567,62015180864,53959954497,57720410178,62015639619,57718050884,62013018181,178140481753159,195732667797576,195734815412297,230919187501130,178140479787083,230921334984780,195732665831501,230917037920334,459649822396495,477242008440912,512426380529745,442056560644178,512428528144467,459649820430420,512430675628117,477242006474838,512426378563671,20669894744,28725579865,24427991130,398961164933269543421546588,58794086493,63089053790,55033827423,63089512544,63086891105,34536232497912903700579,178141555495012,204530908565605,178141553660006,204529834561639,239718501879912,459650896138345,521224621297770,521223547293803,450852653797484,521227842523245,21745864815,25503961201,29798928499,21206896757,56109797495,59867893881,64162861179,55570829437,408630210234900743977504894,195736426352767,208931102888064,261707661021313,195736424386690,208930565886083,261709271634052,477245765030021,472846644777094,490439904563335,543216462696584,208932176760969,204533591281802,208931637792907,490440978436236,481642737930381,427975384820241810414702734,244119770468495,244119233466512,226525971714193,261713567125650,261711417544851,525629111111828,543221297156245,512434432610454,525628574109847,239722258862232,244120305373337,525630184984730,521231599505563,525629647851676,552019000922269,525629646016670,516831405510815,31947657376,33021399201,31410196642,31408623779,33021464740,31947067557,31946543270,31945494695,33020809384,33019236521,26577834154,26576785579,22281818284,3664450022650534889795930886317,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,60940718267,56645750972,302267762492004626020765885,274910391472318,266113224183999,266113223659712,266113222611137,274909317206210,274909316681923,274909315633348,257312835670213,257312834621638,257308539654343,556419732115656,547622564827337,547622564303050,547622563254475,556418657325260,556418656276685,538822176313550,538822175264975,538817880297680,279308438048977,266113761120466,266113760596179,266113759547604,279307900653781,279307900129494,547623101763799,547623101239512,547623100190937,560817241297114,560817240772827,560817239724252,543220758712541,543216463745246,279309511921887,274910928015584,274910927491297,274910926442722,279308972953827,270508584964324,270504289997029,560818315170022,560818314645735,379611858025047785011482857,275657520292919820109484266,33946116849130403926253,2416744296976998188237481873647,295012731564574974149791985,25962752021863400147132925538177266,27451673835331179581685,275658258667057333818495223,311907879299243541086212345,23909610725211147211002,2416152828,4026765566,6174249215,10469216512,36780085506,38390698244,40538181894,44833149192,3490025738,4026896652,7248122126,11543089424,37853958418,38390829332,41612054806,45907022104,120960507810073,129756600832282,116561923903771,116561923379484,129756063437085,129756062912798,402469848453407,398071264547104,398071264022817,402469311058210,402469310533923,391706724463775440139620644,391706724319651455163306277,33650680691584670011686,31289353326164871090471,33650536567599693697320,394124871286943072905269545,33945864629959086248234,191337842970923,186939257491756,472847183614253,481643276636462,468448598135087,481643813507376,472846644646193,481642737668402,226526510551347,235322603573556,222127925072181,508035851194678,516831944216887,503637265715512,508035312226618,25962752060549764190503219527389500,101210296638,696978715159895089184689961613275071385920,2525699946428766109927489311042,110874169667,86178107716,37635807919851809476934,2079954478262363281442927644999,3179184782133857213496648733002,111947714891,111411237196,86177911117,110337102158,111947911503,110876397904,20203726429766389912307142815322457,295012141304800008190693722,25475964284228668315065503156441437,473913975381508598435877214,494455678061052546466845024,2525699944067294602927847412066,115708039523,2297839181240535331792960917860,22068380863841420033864592079065452,295012731600610359648588142,4100197654363700845708936089967,2060145022143449308805405741424,117296390357397353511685126152612004619517305622897,2476152119350389026202514690418,2139382855178826834701491671411,2476177510334592010144664064372,113021456757,116241895798,102822875511,2416724952245188803111183749496,116243075449,301056917940763964056211835,3050464403865959057973161628028,24989077512599129068293972283920765,2060145021258005580073207730558,291385511383846930658562434,36750364204313750999428,461828554846805749273661830,295010370147117758516138376,85080409585223917500413821525277938057,278084965896596592349352331,3060342529211794655077981491596,85080896343200216257398988732896514448,110339330449,102823137682,27894593875670921646484,111410909589,102286266775,113023685016,102284235161,110874038684,101210362269,2436495720376259463441191375262,297423793991242605182685599,28042366043830084112801,229723062631056051436032418,301057360662582140735721894,30550979072081988686249,26123706470962144219563,102284431788,3773395991840173693419877044653,696981374102783336584288512231770890441134,30551231273664879989169,228514431779182799805551026,110337495475,3119763651097492908273139454388,696979375635865440794415236090395668844981,66464969889521584183671066191439466937,3773388737842498116878146539962,478750269027835068952154555,304682514663746579754258876,484784271504135513069195710,3819501137640591808,228512365455543600416166338,3070237586602510439716137669059,696981373615926277934134157719443315626436,27894305440766279160263,272040926715923665818489288,295004909280271238586569163,301050571450086497807700428,308304126367774272855937485,2525627403204806843238224007630,2198811231504886504404969624015,113022505424,27894305440764130464210,3783299521305122794240196153811,8600633083084024076584563507335640,27894305473754849219036,308303240906006947791933917,470287788290532664729211359,105505984992,470277161668759962972721633,67797605706495997883648211980384342501,2139382857244862184151906390502,1881890119114936044387171766762,233350725533615477018628588,27009186215327559356909,302266581756288517379789294,70456386216624327301416111297609929199,461828407236833154376339952,3763492480381354750471275680241,111948763634,2060125676083438264403349377523,301056475002715806500065781,25475914766627096899847914416869878,3050424501049752422387882791415,102286004729,3773395998924588214412358717946,106577957371,111950074364,4129922732009881355041239863805,3793203041324257920268678074878,102284038655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 74417142318010873978573770725654154619326477529684172415861167330136129534819412246511089457306237911444458141609693565835989367222436887070747825197542627386069627987401932560416010182679497056471946975063056851994659955007741954501439088811198758281304844529878609935284794415893288336554318173521991986389931927730607063020461498236286333374216242261633972203167251212974611313464931451483167363204816476002045342852134209809671108846128107414374075041823601254399869359270374645090591987012875042757096043814879846594855827500456358655393826856465885325123160844917671554200890732918974816909784516736462448606257793491189993671416835240555746269331132980176869804121779651349009431405641943551773489274594490133387613500570715867493769303247065025218815579469507334383274742343955009830327966230685113615169452146492394541021815521524416978627860652317228330408263807253766510313864690492107261936692040033920156941157028596650018181885683147891811137368570467679323599283574048331585358831469747200049568488070178175758969341951923532173651866272443797227861196589715625070803880914356559579204251792975253184523825016951660318670737747607968017221971723264779814792052374305078357511518171264377346866460008988189905187939687926426576276701641584597233046077115034899476205127700901651360585344575020722317062914061232711640556349694361576401435085601257973545624390980934171951142217496745351725621156366351133078257460861237159561871874174785895171155505645775609054632700990724516682306367567131020239867749887345306875283345091485164245586082594041681686380738699481028910044298661313679416745858893607348804646748261480615273956315608550813119121926076795592824032925352650346978003063889789447989637198928921636201210696975942338212716226357105934998038445194132820894807475516578591383673653719012838081572826440535109790235987394328525388284231528676651563048842167325189103955752368558438855649646337662426730965387890322386695588679685226582076539070912687815776723870099034154121491889557876824944462697292546235579972288087538074192068890836249571948477263520309226343213737860337189982594809827927319535306068374764480174188839796807994109394424893892945460321872176236421874855934361066016473418924091975172794312566780582806857175432621494879265220262282040059631407178017003777450598989199756801777994681378869267692442176288757865625754101488891489030736661117530120090865900042627744648898335511644982083116620981486448249527747281066744433202747933925853149746622789763336386477931186114018050373334547057785491080073268161713534177668838895030814387244730485745352630274350008713474959346970796400793829599220799375051416482642287700443965837593100548142854400385976954940871532025743959698872506794836180443815799468572155892543571174388183886349037974888506239383013415677567403976542759608724955961898931619637592309809110033821569821359578755358678005171333651524456628470735559865786256041580755205960126370313413881441767336313662409928875424493718986194663094343559797496007943007486394231040649843166828184089612659468524514991066179684689887663524662723826735658261761690211773778202015476638254288095178578104930927886400701119532448722824908051290916129360427175963884966689681807528915290160409327280115263072908036339180681972883241906198295848827078940737345478653036398440942831009513442616873762520667030813775475060181554421685183647601965250507400359631565863627016807072450848336903144525036378350870485401742957252936912112929345416840243919950314484585333330468363271673362949147454407519974551148393801892766139533615814414460490507221337347144436719389358691253009246337866259287044384465955501965350868509849925166150870750401808820876937439692704475348044503727655544019479357501176155855759183997520098036977666987868123592565254822978848595453457249584546042033357352346559897905126396136201190748440442739990087925058998387651200169389899558281253468242837208012779573387038491695544822697031240632629217176784492540154349547912419363566561632568097703441435013028260304443228243204201646926860995204396924347184310451305974855058399863574135516952735345513846234273560879639936903307559313050212448753304639570914599915767557793608996839330127827962541730587964543929762834024778981330941244517448907113177037381497267761848539116773610257233882828200657592708398373144370394413623467723461521447191987772961125099344468523949571830710274)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773381483992414502928971338240,3525797111177821447951515521540,4169529558678970041954773570054,9817300338970708342938067867996681,114095002122,3723878399419406515654096589323,10385831768338971542009828030419469,2357267556681259363553881133582,1881880445346907620353327534607,33208120860027728302608,3179184781543543384335481311763,2515715418195150098764623778326,2079960525695456527984223687191,696982703330274003277621201394617241899546,1733320387077744279796490441244,297430878405763610013012509,3050428136091370625695795515934,2466237713242430244858865783327,2357267557714277038278685790754,2436495720376259463441191572003,2466273982050450724810612576804,308303240906033336071000613,37634654943360616010279,1733320387077744297390018794024,295011697718145550341771817,696981374102783336584288512231770889916971,2495908377567178661045159596589,3763492480381408740881655829040,302266581756288516842918449,2476152119350389026202514788914,195869154644657168963539508,244588337076039802588686110225809773111,3793203039553154298817187156536,4120019211105230444888229417531,301058836456188620449813059,250274653576205597506572876,250271259014801328384217679,24989077542822864908519858592584272,3773395991840173693417729036881,313127431740630872017408687,70456386216624323759461067773664432816,3729389543346770610,4090301387899555467252321817270,372358007887384040822149816,115170382521,11463786408084605640831357641129242363168166586,37339939401337136353979,2436495720376259463445487063740,461828554846790351815905982,106577367743,59818018515166774244110451217749119682,24177890131257704209623073411109572,30992789678531565876414272769594053,30992789678531565930457468298040006,30830530399284500837729454481380039,1938453072505124126963317885601132298506953,3119763659362643182765442077387,30551285380632888611532,479948568225676996370371280,301058541254246842370396894,51628402275419767683656986693468550817158603161997181866873660,3733781910583041524623105069895,1127141491237061975371358111703914526053196,30506011848043778176238361639555917,25962752079892577412450061631656827,1140467830730081937471939922818361377535388581819847556,51628402275419767683656986693468550817158012325721864005456814,3179177518985515584926566388655,2050241501534018357028809348016,232516966694209161771962921870487032094780667834845968364854157509258555069439]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 786572003476103921422460212242253500480809033749207710278782722650273247032454052386762037486730317495636233141729397870399494152025845130111350869330727062048891834418512056406561139596337824767379764240561888368815625240341211069989069447982137164146527524315295347182538146282540047033421612280270555109907116774978814842106613863694966421492584024084992250900531616661884939395174379656195931571281030549462288725583492058725974712549921746415185830561516937573309052652814512813593060459163719982694003738852286997600959448969217194066379140439798797451243334845312694665433480393191016980081739840239952045435414834072669348469237626123394217497960343679577146268772865577199245500630906817580343380204892142452052716445778920036670575424899474482323832468770489321919958057290437764042683641564932735343562436504544442658654553476794629510290158238265124915712503607295677948425996427968470154577474226553004140436084983775405463726037522298289634444232890505002743181885243868990139959116674211933647517073107470769653019490944348126691599241882757566027201665058400722192447499942800083856745482505400412492585783324688525345578610548449365774326959812691695754337546687759995099574327913767580547214220346151829440946683189706042445186301192400214026246287430408494039909036931614515623621295911563883730398466777983759530492423741943014151343188139198563280896927425290689747015858333021618086873554093289131096331905183422666135867070372312335474952225992509281046766705341459413338013255848132813281986388889099396957468990247935896707095564525914323378053660628640346020478432160390571698082616939685266526068485354068934889799738010867171705237574971813953583852516629582233226825955971971096226202447838358415567525229488252544813204734238900097763977473617483424152457485076806548069899724111522852106982862370870610226818779727512519876484916538269461244630651618650703031449664566285309725609645860480336552381414937225744838980300406121195921791708233070826211003310500489289373527497765942598342670909591891041148321558772097885509653631838617647332526289568335640665599833877490267283963995164073497285685039786776355016510409052566604032116059506873839976135426243331872582608894034966171159913263742390717244076415280229027777328782320820641568261570427604579948879041418494950576290977817781341833911030843278337849652949238476458781059548371963823721047924191260969274257194502141607703257984103893678306094845299770437636911235846246649954517597640541150451652391997174160605475813467627554138782007160662240082184590942247786132957815400998306737670549095721088830576142594554962882783900907494888824641616823875418371940213328572311499121884596506456404217093558910694004855202152128427571923909931330117993642143105695660492436284258008014025592813058450395852210854122565784416803621329598890211915517922352213506159359947839575498789094245621381040844591279689743325478593829472855672425452232218310899367150917018215049155495166653161633570821457705431203642378772658202393068135108535151648390031289118118017386461)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [70452816175774495827795735522111001631,297423793991242607867565089,479958604479581744309409009,70457359891139638563532955323616924916,110873777397,696975387951878086046353748768250269406467,3733781910583005487027845076356,116242683269,3773381483992360453135567295878,696982703574227489305465605738508566009223,308312981777792938081490312,461828407164757958756636045,24502240263406274219370601326876046,3783299521304960605267365434768,114097165713,253228318989209752806616308309103351192,696981374102783355927101626065835537733017,691534197451419366315262964140858274223516,195868859424670205243168157,3723878398533908688737902826913,116242879906,3763492480676610742045980366244,22068380834827200363113491885987237,2436495720376259463445486867878,460609887939227939716797863,115169990056,84567299498,3119749143249625618192473396651,379621450313938518376617388,696981374102783336583550534367036677166509,85080734083956028483959120700346537391,25962752021863695313052498836362673,1203382022932770409148087100949122848658867,301050571432061101766022580,102821303734,301049685988345562901714361,3763492480381408725488492254650,2466271570988042082564615312827,25962752089563983969367094224262589,2292419178002394448254877134422637060822467,213351479155282403686396023352931915205,3763492480381300654491941311943,30506011840789780536712618435155400,1399390647724131906847292196481246332065227,162184964378319173067663356096038966732,3763492480381408776077034001869,374776154674522877107836367,3109852885197285618142229108176,67798417171261757632956485501488141780,295010370093037178250171861,3050424501787622185336264857046,114094020055,113020540376,3179136414621700494063458063834,110873253339,253900692985116129179112925,241814238730091270764697054,109799773663,2268127411667032521142139196896,461828554846790343225611745,1822468994867658184605565195746,4169536812676645655884194387428,24583548243775866126092999677253099,2436488466673677744486849549804,372366714822651027402135021,105504740846,67797605706496000835523644320311875058,34831632655246777521652,3464754698054845873103065190384650560853302525286460157316970313029112,3050424501049698372594478257658,111949288955,297428516934256594264888829,696981374102783355927101626065837685216767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 357950227687524685287847806400400385239949420178212461711640446276417853538429780190274709181626489899825028155790905594742397244074095643597922753445226224730956372923609016910185903977924538706356321704596810019248387706847913881874497031586333708884674776102148243395178621343707708844792612972938017764735362575358352581883842513488700518915682787070214675386433941034055973834445226784422327053478161408759645525079282239152547361323232395648848986584119533854614595785174549562503943542176964253802464777544953025903790144139993826110963775625259447523671488537558022549755233621258242497229249532010730882258958256604280435677467053530730924926591593722515927548928232980251086718261231458969209166270119000221232590468811907498177139148601162982577011687044999565442098041934051377238311290829891156113289073484524044063540270180714214255485471885616725785065951648022975089782798720109323722206781212157995715608081727573229684161431128518166534228992317097777013312476653167702701374329918918340416794294159432938005882428541764488733873537287139261652644177473380751594238493904004821724392642582322658118790788613335617558254939683123780479147533947516608534368879298018956501099645208603313013218943915507211107175673780670114297625206910559492404032528172161303447608900092840368951933462841440799683208162653754589831854737291337881122443707882853575790267469975082815868473170129119577574169344160259224447769929447764158916500273405907835221950792287707707660036411521619353929477034720389832758487510362764584986352042585105289707282626758773126002306794011422138953348548160524426602524966626037799249409001380680771811998974626474924763886141199069341839103664745200554529766080179076362703367940902156191060393778363816451516344335399408996606724033023843124404697516420169552084539149581777811733787838388296194250472581479550407668425939441500855456823135144525650705410742576610001359590951244578069906868688373616801400218579752070046219377498530308774155471750620263223170307167618088781938415767052899165046289121507765742485115652818914274955407767048764911407876942106348366912859953004299026850547505853095181373811086459708913633826650983097046718137081624378007431404008581384112023705507412637102788195321990649104135756079823954131461435363114694532166135555590311710501971250743670506350418649033982713133891727190178746164687713716946916006151556129653868779671437518504475236307434746682703330761301288440014527373132502413414187726967649015986509416178613425866104544454365472058803421216484298224834055895211329284518908518110896517368420958134753704455481986411624070604015709281771186857311859154030920482058713214776854764641505915934415747441186939174713148418822259698102104401908801149932227290164109812087721907816149953113274162385970188223940414414755261803380905861804131523607085535798609801083547521759696109749969624468098586878454622829347910643597797686190056523651138014805289006332833658094901600191342393812766451130727912803274782834335163165465917048712523596333115925079957542236716273788565206362933166589)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [83086648750900355681845256572353123841,19229903307243438914797794228835842,301057360662648111433389574,3723878399124258614864468776458,70456386216624325530816945786311742990,9317956058027188911068416241286539404453251273538647954962,32470161148251430589972,2228553225847625515833628431894,696973397761173752458366480077895551161881,30992789678531565876407676504610330,84415795448678549124518348053125010972,454574999821002989960435230,379620269776376397172643359,1747775316915505365225059051482657567086118,304682956502802060767794728,26043881735241000870702729293338159,304674690433802035743036977,696981374102783361978372380764608531011123,696981374102753647790356852824752967390772,2228553227175809090343743526453,32470107067659619964470,116241962551,2436495720376259463439580763706,23909826915584906827324,297423793991242611088889405,28337117550869238257215,37487134778853996598849,33649779844097590302278,36601258895891119216200,23909718829193849738829,20852545587093990983670891913942606,34684040540910610683472,4540129834176255570,23909772878986988361299,32321614270791040505429,3783299521305050712447506159190,85080896432399606458278514808098428504,83086648750900355681845256565642008154,2436525943521749829172438079067,2436488466673677744489534002780,37191554706249824999006,34240472037204135482976,32026394321216353146466,25962752021863695313034906650318435,37486702611429177890405,20203122241275216585851254518814314,470287197922664710911759980,459410703171527897864083054,3723878398533872701722326570607,28337549854633500841585,6302367043769875817626728445280767012225681081509061465714,6302340103544105793142737165107054570231365183679503930996,6302382013201020692846157153808662388849720103797525976693,6302340108660476702634903899034740520565208414737445295734,769331915280915244595490972308491881009722701884298871,769334107533371240949868277835740955434252185783113336,769324972166845244374704001408395320737943438736365177,6302343099623354465645840588992441202146656137307305154170,6302367044866180495159252438164740425727650180106089272955,6302310171990930117167498682831624082177129205874772285052,769328991653219726535393087470237447136178689814173311,6302367043769875817642679424648828734195855073675620783745,3763492480381408751883483223683,2228553225847157128276899796612,20203716526246517828588604154877573,32174472690159508330118,34535655966782998517383,27451890065298370401929,34535655962384952006282,31583672463447323907723,29517529023204852635276,36750039967126250624653,36159672105764133967504,355432160788891122726409873,360275537912893099765470866,340930363831955191593768595,340930363327552033328273044,442485446296811935570007701,336094070185619924984600214,319167042423459685991585431,324003336069812544786798232,355439244482730615270086297,423142632912737698656753306,423138205676134613663028891,51628990873447925561890799926310870075787796453330564322563741,406213243949297436000261791,324003336069812545592399520,297422908529495076428682913,308303240906033340366493346,279289906697023172663088803,297423793973223807016081061,1198400920284492276967687263910,1267801729533547841065361479335,8600633083084024328786146398639784,30911660032861337989466484223645353,35049271596843900279592537636476586,493256788495342665231177387,493257378863210619048629932,483583611051007752809289389,4120007120223468589941995542190,4278463445251997265129083442863,4278468282136083506145896502960,4090253029095270880087980480178,4090272371908672979719595071156,4209126711137056274081923864246,4209143638755366494641562392248,115168220857,4129850183324784999436325656251,113023030972,4169464264581917168233097631422,4169507793586349827613654259392,4169524721794883800937960511170,105503954627,105506576068,475112864947218479671547590,475123491568991181428037320,106577565385,106579531466,106580186827,479956833592163865285170893,479959195063670864927069903,3931849907134657444862888711889,484794898125908214825686739,108725245652,108727801557,489619974782594029768021719,489630601404366731524511449,109799380698,109798790875,109798921948,109798987485,109799184094,109799708383,109799904992,109800363745,769326433668504356007561136724721438803499027883497186,769326433668504356007561136724721438803481435697452771,769326433668504356007561136724721438803450649371875044,769326433668504356007561136724721438911589816986900197,769326433668504356007561136724721438803468241557919462,769326433668504356007561136724721438803472639604430567,769326433668504356007561136724721734167581387396617960,769326433668504356007561136724721438803406650383505129,769326433668504356007561136724721438803406659779958506,6302322144612387684413940832048924073078285569441108727531,6302382011008143728858001093339183875636185939625637189356,769326433668504356007561136724721438803406654142813934,6302322144612387684413940832048931326633203257217767577327,6302364052076024206722942206459959457950440394332409566960,6302376024697437221479648131046109069740937424527894648561,6302322144612387684415934917461238131982912025663527851762,6302322144612387684413940832048918026678209993226033305332,30255578934535570724597,34682797512225863112438,4863953572553266937,4863988756925355772,93911516562987361895973599004159770334448070301439,93911516562987361895924068104256531222760883885826,93911516562987361895973599004011962194677770622725,2416677798529620899475105158919,19797969280834683930549271726266121,6302310171990171761160325658483187906532414343949671864074,522736861222880464553241431856947595974412,1822460533715320677875036231437,6302295193059266303195674403200307543345906516409074456337,769324972166845244374704001408395320918138001366062867,285340734711818994744170266,308303093296032159240263454,302264220284781501363099423,2060145022143449308805405611808,422939871808034672420718025832379912506876790354849997964168271650,2436534410725430145565474789155,4576066273292425001,3733781919733761615448401385258,6302310171991197655331148730754122110709702603178446821163,34240472021809630517037,26043881732822558899625518589286190,20447046011897116604632826269275952,308312981777792936201656113,34240327906621554661171,30831778316589461103425851427264310,3464738239995405501832393216398221656574268042107508329691189013387063,167502525477800362327216208234809530204,422941679686993035565947864554900284581570508481129222138890688350,460619628919076135833966431,696981374102832883205835612903788915726178,302267467019816075650635620,2416739461273719753907621893991,696978715322273227600782983254887592302441,27156778182317086840683,2416735833905766943472515979118,25962752089563983969364895201007471,222467293797830252358309746,162184639830051325739460439622682810228,769323143683992468651653463770083328548950526043494265,308309292086678227889592190,18256337770557713761610021663283105,2436525944407211570107343935399,2416739461273719729718365951912,2238410805652363463629657446313,3464764572488383200681459741411089158035179148541664638688348937263019,2436488466673677744489534298028,3109912123005168592740819736493,34978377824552296486830,85080896313483610685307660605617280945,769331914522689919143887749668062379422038423063893939,6302334118695614465264566957135103082806078311055096158170,696981374102783355927101626065837685741531,19797929666752836502499743209002974,2228558066273847025726294824927,16950613574683404086865992612748328347095570400,696982703574217583366856799374141487028195,85080734133484513781951772922246633461,3763492480381300689674970961910,277154422952952319775224271699651991545,373576969906822835255121914,67134046473138351511050577483606923260,91546621949,84415389364680805606876328701983332351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13258553635177248308005038710064056904091469833826879908404403517402865563117332594886661652329703254933092206916262184827774792382277771776838142624142826689374612986043724674887600612820339290054605957729994796633988223902394540098669738209207240647557739337890591693464395042056853106523543527466801643443191947215237416253599459587513783927963127681911133580708256833553287039944203070852547561508668390704935916732880909028699766401814711444834270431617201258420824593283177785738886327241109790977791940065912536740931104417465207028637359744787549245160913779190305056669459950888430519325396678813432382732858991010913904012391138930464934221654096091958524461436805896395223090249984389834454710067419510016663788268041341441380670257314982230924272010369315984871346955407558642449768770556270478007678975969182798653914894854336403082107026384281802034968483659116822191525618580656099034353859228184438821581040909842929455860448802665618533143946333781029487699139904664118077142375215071822709512265058237950794517343015677775126751456442598795868085803966105556271106583480794786290229941498572006678167310150318724893520579213124246480703277365744189714461898232376630157607400499965178980148138685376691637726105678807092741769032264815020458518374401888398721889835865753032053693458318587025550916354782252517043977752729860992241162562948859724830924864614884629482026404567943440642562256854826634778936474600447604490679833708307864298622809474402128934184128084526969786351121946061076506453462604470939838417807098110106634101447895594877918771640009725920393712678951440298299949635133187595710026161603700779794417330403239655893498547388277034702838484588351346244296276080531646008040246723912155083758997128730338341549170763712024830003720928565908369918159802765729148384573261377799717767454392460303516063382222386298872177553791452530550895368416681165447887623272259040810279042507713435901714048173046808555612233972866356573938286131070157378198688182837644319887843788572400524005041481698179044234812908799119574278464166937004822161641984662521516096569926234042890172179226627949536949554036909090599418247494706484376668350690578321405663451165088615108614889707401648525098406289147303109878092366174300008183560316523637353394182974929355976758428211011201676026586076276737360771810856472690751225215303676155053984234289734381682674329765761341740468528315584792038128372459892036085312766797155391149772045570301677846915855607753016964424133441313495758371672127752902261888925160875476330942547119023285206994957678481931068667901517108792019690924933710666767877126103022808617305363274283408271240839248472990755885030889081230896873558160655119399236150589266894690253779919535491150326039581222013866403979464666717406133221851109223035145290797460191918850646488431694285560338609891064315186158943238474412271850079737427471668109447481278139367466269405975150417817756527801358605869351613423291921583144839744500863489618984970144114436764705587405261321023300969385680337308873257271443910908993187802798277171890880919200626056027089778985319902237300063724078862246661834978635464243543539045309368612101261674675522673587305678424539676191742363246197271356920940554311668669946161742235561069139241652681502411866702725307794129529097334359753811147268650890418017755642194884579751426352601195978409677162403125250370462791607561651361975685137563632662629019911670740384870309982454725682598043658764975778517833224427646164253571822657732860817312918741469097776678184170129074374641179712275071365236007951359802353349576445097878519498974522577547104512352028787016856280176990415994347199062621613999953376263628540553015789469493428812830675008730293573731010700662277364)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [279811905220486822755186768686405523457,2387020430027524740010880538627,84416120135610193865603353880189966340,2228558059927122110506181629958,83764784488043968416589407751171122871818587951989646331877395,3842681951956134581177951197204,307092543226093552830650391,2387020430027524740010880669720,279289906678997778231400474,769323143683992468652302599921065805317997857288362016,36601637270827585771554,37191933081186291554340,36306615475246240864295,3723985993964926174641591162920,3109858921414632362678089488426,304674690433802034132424747,26043881727984345999176293940336689,19148892559436573398894741836929074,317309547632615659758158690172641915485339541842368567,26043881727981984815934859117729853,6302385010375280392728713623213037368454876702776279570494,22392978635996709780170508754622529,4040787420632753455921579235395,2287986436843855914930518726724,9612937585880030404177053209725538007038655396531092527180,117291216067217618419757989511375169434893341104224,19148783572349589472217744056162401,2069121502376488532258625379062502541662309,769326068471539103141311694968286268388952485901244521,4107742508908419178,151546839986534190515044399367785551981,2436553755900015493231129434222,51628573983775707042484106452828535977266856097880289236621423,1822468997229237788991648176241,6302310171990930117174809680227083850973428452149509363826,295011108088942715088803957,2297837972314715717163786213494,2228552016921805903403476981880,85080896432399607344587011642351163514,45677323562231731524274072920384882694458347559035,422939870998868046281030509120686621345252681601564817851519867008,422945295591867684024623825449350146981248640824615804208422459522,2228535091960079097015898347652,37045314008291889780870,2436495720228595432264582240391,18823967907038138101692802439321736,28337495925805704812682,3464741531808504177673384957381837431698061987005348030836811442296976,51628794684085679381617939735447566476962792192150907645204626,2297896001934901052658784934035,295012731672674566862411924,32911838036754411624601,25475914766627096899847911732517020,2337507670653596706381431478430,295010370201160965587343519,3464754696045829981900912694800989067506855809288550004542794865449122,85080409585200949090504828480282990763,2297893588806168727225953851564,276876482852898336196401348,37487080986365644445894,51628941800665908967526081094930316874272360121607053725014216,422939871709999856231860025705122291213536993942684349917178501322,27452052210267646138572,36455018197933184129230,3464741532411228570856559381067532656294320143085641829138667276736720,93912497991788045672719565599774142137102809569490,27451889966313866500308,34831632655242214119638,275662537915365662125955287,2436495720228595419067758450909,277154422952952319775224271699652516082,27009258248725089687796,51628917271757789053548726343890609993632264441116896443898105,85080409565393908461938744081897003267,230931840426270136929818885,28189921929233952086279,6302310171990796182025884515931148485840623970046277196042,297428959638095568348846347,696982703574217583366856150860193460918540,2357267556533577324573147830541,25962752021863400093072131648690446,25962752079892577376412466640623887,46773628212527706754082531005969578700744889145617,34978918342278345529620,628608254103506612568437919512816461300472569293975172124856490267,696981374102832883207163850541287111137572,6302331125540261369470396898118732489393796953146167531813,114321721037147482059984202967483029798,13955308070362652726132898336479527,3109856503562993133419739552040,10225193418219527299371861103900852836386578946086748231996,275661210506397087335586112,27156489905753658497347,4120019202840044132796371835204,2337443590648406740186889230661,6302331125540261369468402812706417221563350882297794926919,210378477368560881979758920,1743228744423435303001076013385,168822178809387606603971444087015479627,2228556849082877147605302122829,25962752079892577412441265270200655,3464741532411228570856559381198203079277481761003269571855850757560656,295009779833293012843764049,209169109619915558012524882,696981374102783355926363648201103472466259,85080734113695610434880810926968805717,85080734133492979066594167933251492187,51628696595393059718959258418780427312099733656961743072926044,422940876217872120251247555250946180878328140490368874949629057375,12132781526162695622101293729920212675116538209,85080734113695610434880810926969330020,259947093583189105867266406,3819492341547702632,276876482852898333780482409,422940876217884093968876006440446613482063077675624384968294537578,30992789678531565876414268742539627,123626479682905264308842688850356738414,3060338901991577922423774583151,3050424501049752422387882269040,51628623008664679241680311791635939436578638977145927856691573,2693894148418124077380078541176,2297896001934901068053290817913,422941277952458014978863219403676370876323615657138148929334286716,222468326869541575621646717,34481304692310739782954165007096191,301058541308287839143500161,691536856231969060364920366684918390987139,229723062631075845329590660,301050571432054504695732613,46773494435282431077162269135135054836240686586248,6302295193059266303199662087187662290964617937591526103433,2436487257009826217531498338699,461828407020607583086942604,51628990831542287508901160952628386228871281226177022273132946,4050661917871631396599383660948,3050424501049698372587767830933,18243686561005654557808087485114705637470837146,3423140386208717212,37193104124854432078239,10323273131373531958878941419881065943535282471914682128806,769323143683992468651409965910069356166928569130686887,769324972166861570617318810994872766419853888873437608,17525824341162468728607610947967403,261155133526676654541412781,6302367044866002045624905633933530636762893346251010873774,769327895348585750154366083634656137947774953922632111,493260478438632557954406833,2416716488878863553430177356211,3763492480381408725489834432948,3723877189608053051911195859382,2297837972757563686720450599352,30506011840789780536712614946052537,2357317124706043034587751717306,295009779797257610433042876,85080895838114635599865756829499791806,24989127097901136677734560738089407,374183153098463745821511475211967241250153042697918915,301058836456188616423283140,28485195987994196285893,1842265156787323367406785075655,51629113407227160305423524696363702501333447532580658117745128,8252272182557394473098812446143540415459891692,3296931828932975092,1842276037119825993256482642423,408123098369387322754151311644711466345777104262449862447915211259,165508034338016494684180127125877758463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2368093857936449802396611965774772487057354055468058770225079562819415572372705586946837384045849387426445080751166696905726574133427652351233093361411727764986353339476527479523963440447329424224476612301741340736366098969191196954945422052228438301402699803619591567796930081513925775399948232207692836649529634098159834444724518741830063737005265274538150690566495564297147350862857420657265616007548046777324966191554700278534757403290096026610629571139421721064231752821669754680835506306690577908733968561075482986826763179813493038583369793524803557779394628687607394218412717114373696400558111811678847912551401368837734271403719177847491710910173596925547240833862040281820407183199441590422259305341629936047031015232185961239345439855627618931940281793363429898720184837521397300613874021950794380980025516102040629623711849521830972368405500176420194360674759639272086517527937586051392310986412077659541498643605556957954421624449624279883268592633345684672374233848992482181950345130572239442134066681264639457166841111894399521396365676915933493392074603593007100880174101120816139985249497851758111625926212479401847573503790144960942177198616312922551979119887581860755998123054212752005458922846675937665783178589794809354144818859358087805927580267990863610196489585295429772071137914015390925799647488440627087158599285474661223988786430055451862916519412469732213116263944784735827645099461532319433774626567407676797291757289788953036004107056366110554332681441860029643743872335678363658729415522691468333009258713570635933802192879157162850901346856928420951113394156786900039949188395445068690391362372290873299923996191141967771074300963133350428830989342016057222844820019326636451887564723826717795443284637683757763073445174110875510248749121271521171279825838981928117666597009202640491905087415544988795209803902161903933208385745375010555097206005754403754045568079018125730270901494132025401394722591203727118367250778267834254722026417371819854559288884113835623228376334857155890589296840966490557312252921438608930259124229805754823350293588832872721352308434728931411072205312476860418770598247997866058285921964384819337663968290806359539328112726562319941868769567662136789781970936143172719416022888544215341051555609151028575753000460204584755469969286400192272001096242173406139752101158141533174445557308989092224264012185065787307055441706903794394082876318204473399943992634801303284066487750510760910942003215313774612289161166935998207707144645527861282803977814884809066121369537499861574498823954497175861563861156114088185221394689198838666699505620954403010035234119225075467734052806012121241876158061382691959534773456597589754431380347920435054285766219358605654425919158471591374379453098484949393738322933174545966387922204723745379128357853174402509088992497180737968576857383725641683925252899179237252859755924779931163300888803052437490680047763951518296126849571534382055785623621835237355496987815301348010095563345263064521163014706339404349352231217897391081706904946636901236688360618553793460711960264843073223077871004318263868937077853524607263479920246642437390997160039802421515825901067948877262055601686100388084537467106094954039306356001432227271853215892684655633403761954103778478429051617178239182260790702175412451482585294418036470775890063405339858004529746606426999313407759016116378754851559022266849932156198664791769909963328197331641000640220789041557783088281222530273798333570409771040017937962170334932885216431141762234837710163036966)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37634781048553328581154,3050435381382074904257051630190,3050464403865959064571037162095,2386957564851436698406093625971,93911516562987361895943888443069311208871609899784,422944491828471702979322906841703437302122862139606797611232008970,6302295193059266303192350765253856331993856758577469201164,3763492480381156539303864474381,308303093296051953671117582,10304702164991035805212681543064341,44214974365898902536844484252674918008472383724311,2416735833167915194939288623896,44214974365894249751705042562472903095274088569627,308303093242002159461767964,4120019202840080170391631829789,422944693210810377437840303270719892449573299059490978272455826207,3050387024349290319090063022880,36306507388855183973154,2466271568626570575564973415203,302264220284781517201021732,2228552017806835285576793922342,2228552017807249618943145876263,769331914656494388341229494839902879702218001679260457,6302367041942463520411227838160671621607821432813253958445,2436525943521749829172438276910,51628990840523216675969548562035096546437745186080303216991026,2139382855178772791505962834740,1941294314267947965133415947062,301057360662648111432375095,310731423838972927658335033,25533338594227804314427,4413800345921788736,2139420334093258523610739645249,2228552016921805903403476589378,2337443590648406740186889231171,422940876217872120251202877530652545934371722038756378157824482117,36158464879360094444359,30994037593426349195068616033835850,51628402308344111060217420858179175731354048621518179408419660,696981373615926269470767868599715203160911,33797732162838648167252,3723878398533872664338930375510,204721720151024572722688134050308823897,51629113443159641300489799418615251808406520826705254882351963,297422908529501671079779164,2436545286334863663240038783945,6302382007719140466094928879709206616632240348887980055510,24501794604991983818438259325311960,760334907722110789830307210877410476663266517396888541,307094167260240339969448926,422944693210810374879587957186384350069912719187147767438994971615,422943688457640049098696106599313789087964725470138071910979083232,33507541039267740267925912943696867,310725077222150696476449768,281709381649664939238497274,1904778085870764048800265616895108037629670310339976343989134145584086272989076479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1280598167504432067311093304509612143460910499609278736573021503664417578283374140912729498478557522486069366457843984134474361500844334242547519586337889244560353461021060525564369237128124411661508662400681330612180429129925771513917979864608756427660588688896971191276405983514873194576252332490454745371638118872592333350086637712079429136956408365282762482099196599569890897195268733205441507413907498986737064339663136155145949738441077123069629135426295339774165538747284055982140384475816354430236582330625296746280534860020754341459716591638853290773906121187617960912031228863578924554916193120994449300152103562202843252609050380712029667166340979309080214628859372094369183277525915596873248369914671211479032886042797501740816910181113870540049074085466003026965570981091101304646573708456609318258622551591792084897287615979531095183247368493369098945218682603947403579227709847054470062827754319035146121704994555846073822961553808875969457246508543630833975152100957235371514467447053540644242929862345506447665353716343956406164608301161531273460426151918762467172779300640704808559186559838199652946835973536243652217068721707535264394710627066981005841733289166751881545814372070200277191544123319748254469048994816105438357091669348760995921946068591800442597181307145846201179089460122525524126887266465168015342774150195202992352506379464933792760345485914311444163444366464989595329749934471587010918317005361932782075418709961820143081229239000996495531857329765673299603112223711760712676156002375562283689657498639817174562295503376733261259376733583887428286730932156645709047325774890905333431302994231010864306429313319588458341490619169069871072760604468563224416689588903433643349480156705379131438017857649018766171477511515274494464203549100610212181612207806444403424912526545705640163059072598222689689036113983007710410956906009469222412680244059475909171918291469585273039944950910700755821144369847597546684822328212790523452462534232896872118920187600834349206061712431237438384460769266568674417301077280572199466255462962148271668876055002252127754342015488868722198139858422952390231338519968154131016004822341169174419702611947907026989809762647366517286664910366081724098567967583585919813409757285679847858657782212362236183600500724712614205708348181852955192308463356519720829778788350143066402661081994456226235796162508759837214527605892211729009158378126036966710099941348420580346398819952368866149236874849666062877187714809437371283095474920018772420845771639814320869774525756525547876857877605923900837204538552285477349266499567970729582333443995642455375376171129125562860491730594040908820088394378707706298536630199258182127977656649787020968073193149096260538873915465453577432917345056769023941222231156699861814878287444731731946132451531705571064737452777832262997732909801198145188324156404047054699359206619582435351464626852713850836481690258898698742672374135705695604533507771736667382419777992379503906776804940713390737057265938584234734142488)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769333741176652888927603623011376580047554391477460166,1260165177169609706096111527340017896493736958324055244,223678285760878498477251789,470294576908542163070753999,3644650234838800546445638769873,2228504864829659626215131323609,2060175245436675758910058470620,93911918172426840770473627288059907382375599185118,36601078573765005843683,222468326869545973665930468,2268149173217337386396398394597,2268149173217337386396398689510,243021246520722781740604648,28189921856644709293290,475123491568997776618757356,1822468997524277513190264511726,2297839182273679124903813586159,3464757988260246273134603843987430260866132346123492239501290693336304,3723878398533818590357076352242,3723878398533872666546276146419,3644784427818549221708359277814,5575845161403293275908102450942037030537993479,10142403264407387631154403240320280,3065356290900339757979852379362774115574232455392732060980,754365771577989290141782721246703898126856014936677748,20284826335851861729320266833141109,37634654943364911504758,85080734083975374691255843334925360503,213351479155282402505389974711704526204,35273525725333334072701,37487243005998113791360,37192960029470452227458,37488324131611509562762,232137076789023220387847565,23319422840687685049743,307104349916928658944433553,93911516562987361896023116605583161166904549580178,769326068516140595532214934928731514289997182729067924,29518339688731844582805,275660471844029208750071190,37045295993893917236633,6302295193059266303192350765253845450923610463966514781594,295004614078322860752018843,6302361059651600215762461071158475065496077764173415980444,297430878387744801109089693,272040630973543352835120542,272040041236183747312164255,459410703171527889005485474,259946208121428378947198373,279289021235282238562311590,291384329711228145885453737,302264662988605082016062890,243019918301084286475345328,454574999820965605759786417,251485055405562098671164850,2951402603913293970901254086067,2545476756089449403287930674612,4209143639198070324804252409269,3050430545678742395942117088694,6302295197078574244492329401603783745038850782002236759481,4129922732009214690340228734394,3783298311641415384663353433531,4090276000014495575089557380540,2268167311384726566704895466941,6302322144612566182932997736945847563894118752503444413886,422944692965566191376523757257700889285350610688136693106968239551,3723878398533908750318340185536,2990941722028486155076035452353,4090256657200985369275139726787,4090256657200985375872209493446,29856964834787577992600495460949447,10304702164990592434862950156377544,8600633083084024112648552952438217,10304612958345950833597208045690314,10304702164991035805239073043881419,10304702164991478743359784409112012,33832327020622881016240913838644685,13955288212542417243650415401246158,10385792185693475230774514389130703,20608176124192823071773857920720336,51628573968805910031599514087362838241738722614396741056077265,10385831800987052239343518724267474,10385831800987052239343518724791763,15091123008167146522075523541245396,6302367044866001893176411167831852267438319283164958563797,422945898512411314405078588689469736409803461878182632198799498710,85080409565416877166995646704291880407,83086648750910034172654521025814076888,84416120135610193864954839932163857881,85080734143412215417198796830121139674,84416120006802767036113277992681086427,59819560017913150879960194246011723230,169496854308714830139764693340192054751,14317775398827192630992840816747663542198672864,5575817938813371564616359048522071755047771617,1248192555934793988723529972610682611881254232887860706,60664682252001687756168255950697324383790985523155014730849772,1842276036823921285408309911025,211586961295173613380836850,3464762926380880800946586712685251656619112841894070698781849031155187,28383270479881270318929765856187710389738509122690528671565388259588972023,2337514925536680037839022497274,2228535088418015971499210841596,1904756372534816098549345085952924588741783841770531373638999815762748745566264831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1191959279094011769897942370683799422221710295400080189385922260919419018763380870442274775403827458371940050665719750130743175842034231553826435961536307690180711172639585244745010651441870213512830047215764824706457077541938556927411346691480387061042282921312451773058339271131705469211020861791957503343795689525336439637043585883703377774361705694831066285025519373948343898492632313703684965440613453733461169338130059540542017709699074817592339342035827761721777117116566235706452136065438796949361947482269893107794581538664237451473640804357391899610910772746812084440178539628488667358694179058289877468994207278707543334528856777797701609390738496918529637482499325943905783796292131263268430860535538864591570929160368166595658687896247778871081903337352707211420186309965321835773546737129449857844717966056039642825693799524335095317776303600000443745426509501102399662748253376894821272678301697905780291057218584161292551158069216271105073752247900300503951107293549341740825904524126261085472568005128754456302197129061935643885164804937228771178506161248951326914139061739133993011431738619566553652214605572081746792005289425979650689754553591362906874661873459168464339854742538139096701969356376842825015792792459966889134110867028310474670950641427214436093726383440904088975483776107102506834739468800888801732369428383648797528818769323354017815694362270397435067723494692235201250743721299608149366266818482726899864464647107153642601569514436103543077581271180510522575575166728956070397488847502142930843728352444636802379267795001784151248505943736606605551058313443706476584936126624895551091277906625466130556040377103334183942603103124554592942402331616495237808931968960077491731670041696045519438511492733601778083485140521677537721058896351979629330917676788682455352210303567930768018863171756506372764899269445674305420529560576975008000458695336540029081685623105492914800503984735696241912943273953352838593796306885467114789042641691496498350221574267088355031451195969748961312386369048850508235555673574126185881207840693294632125176930194772594868018966788268460740156881643515440182878685510987027739243300444557404651238422609159743521976630335230432070285385372333147884820911682326097593733681656571382917113756486709830490378211018111183685269839164015095583645390492872091982786011428770496200559074856678352879920233016006240754462016964950386711328636765807149928777229687295116983911465251038415684914956965659328556039707606294229569666838293065717693808159788832716317774921470113341569023516766550040829455592029462658049822534905911470114022180966896572063119715646081005488175222692520294297508194712916267433262758070285561242540459630645566961387276656947817456621669762148055703196492556247338421518048265382641507851091067053467218443742184588376780035682276581153915503816284829946753632217673727551268864058302211676317017499958328536940764930890963297426890435136043811213903013137543566266035659569498187411170268564099552166321038525110665265669435101553009983073253198471907981790623682958114926752106084919774453827217847069021747646595434446802205502032605295409234080126327605237843422884706532630522956621271438558715391594202103348020250145850608204152004141369422064113504027836695252)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28042347963452552650244,308312981777799533271424572,1881890118967272017599482240638,6302310171990796182025884515931148487021269636158240202382,281713808976379604833345168,217632031421548735164194449,1743228743095197694121862143635,37488323869906533654167,3109858921414614328486222700184,304676758396687728357285529,37488251812312495726234,461847149182795861154799260,422944692695802065333198746073122595846856393189832921847797522077,6302307179566684499518779018887668851290301799320014691998,307104350925728376260304544,2228535090779487476296339365537,51628402311337266413471111364456275055895084553196091330666147,272038565226472660842094244,10304702164991035156725125017771685,769323143683992468651896852681700371117137807060770470,2228552021201900888468440915624,430393531643407235837730474,422942483155916379241478457615004861052136538327559054557588102827,297424236695074984881856174,25962752021863695295038106232692399,232141208715512371920543409,6302295193059266303192350765273665791802227645541292318388,299841940057662551689305782,379621450422038109479050939,307088411101351443051355836,4169562199379942833079845461693,28337333719248204766912,2436488466673623688094765653697,274453169950472785764130499,28336937351888429031109,1822460533715320677875035840198,299841940598147285410946759,296213834703536110908841673,372367009952535204732903115,51628402305350955706969185505300668505588916500436926923677390,2079954478262417324638456094415,2525695110135119790055116447440,36601583168240442187475,6302295193059266303195009789232125647680721560560207273685,83085918465290621703733542857626164955,308308849382854663074553564,232140323776226381211770590,276871169560024181851692767,5983569059884847802047360985423009488280213010610709405410,422944692965572178783356492634231040231189041120597468548613676771,37272306354354142867972021413906551431710042627813,383169560621908991149091840032848311675872798493056743,25962752096817538851017276697386728,3050424501787622185336264335082,299841940706251253621759724,36601799402618561011437,32322569069099636367086,422939871072436812805091373820373501724101689936019620621131849457,307103760629918017554521843,22433835009961551175413,307100808394204299137097462,308312981777786339131891447,308310915688318925056417529,2416716485041508486718147174138,2832519253416520878227651763964,5709671387402847277358333035455413774404755199,499305255254843847641505536,2297839181240607400385604394761,769331914433486938349765257101919506331398794061946684,2545505776950740727013127987007,6302367044866001893176411167831845013883473652983948255065,6302367043039124846512782520077236548642307893115275222899,18499429533037061077522700530786164,275662981177655382949371765,51628990816576510742632714404472721806477786260400336440041367,51628990807583891034314857357829536167455453551010168326987679,2436488466673677731293783859104,6302367043039124846512782520077236548642307890918400073643,2545505776950740727013127921584,6302367043039124846512782520077236548642307822746531045328,6302367043039124846512782520077236554545500216869646639069,3464762923166882097820655313766463592900564871400155309985090510397408,78161691818189177981108622968473606620161591082489200198133637437490465752003533445519250579698999824173124825492733315594609569069902095723443719053311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 153234544823262260145689139882246555208624778867415429184502721821854333031548304367461359425390605134212953271615435215379905682762747011543643714511066179932764038862048769780857014050660660174877102863079278582100203260119301457905679753000104270001001182507378579389778208152206405308941464756887870698176102066648477936878236839001778949168578160416792661460687990320977225361949591731641562334018531362886729685414875430831399349116776860557332853481024102670551421945238769514131767462509534617120345339813622948557151224565533379628923131343872453639319793175571579012400718369293021717980763257580055585803764716000648188195358894262665903908963688311567071311601061172281109773110609920100050891201739322023755228633580858795592349562680808497836997411300099141951420766914926744198134694176919600152400297274804637029124221760410499195506020209708292002597560662846085530569542331492617162227348065920735726224100715844207158982943994178179463323084693444325554241926861178757127823070653972338657683512520955445142536358965606147252580921702410963222934643255613083966358059076936313934702583907320490968613732957444514045013660074878547329400732624542587243117811910663831752404871518869361181964736926391156208713168680151691657756362931233761143390536023969128737332063934372886862716336048189186110130550261925664251677744027163618169323705029889694668687818496793212661478395479429743812863798321210361817710711886112168605641857181455562731253952864683433330745805229503715353527773149542163877607716360156332798661482272222873921645098910449106755730660687614586033470764437207629463048784149404835407058419534487811855972096788950026524057106287413641785367699763900374260530369905413055136104804558112625980457302125235267192809965208520990159991374377905360352601688969404030330188259811934207016753433709433722733149365966497762843274585092865964322746606451692835756271330742261645222942739016518151928427493208628322360265955887496122709683626892644166411860002863788219543889421391036930829611869369162554088705435572397343484260141217074404583303212084815473752046032195187751135046692099991799686965001024949116318801840905173845985949916011682902913184529595712790475383627739320664877806536915712913690010759322827412749049697037300761205319012852994649481057830681536624917788482214568921837959200785545772387322420437250056289955508764415834539291465654687942535103144010012342009209006438745927497927617991710407063331729324247947224008708650025038401434537883778187333350434180322221353342105251216669741024706081080819404020084765911477893856812339855255292019112994400834822344868039591595051058481448800310025382233521151241267802135258008782381482302935164707293258467459507275661786664440199296059195801046320861146277187457254546595271049489660493255039515063014101114096367403593704109463234981615368109494887345790261326723110646176502819988772389251125255506449891202742099483625273079089100434168506914725891504776172463120482737120165490087176461386095771846865611372462413493846624845243044673627195090778898797529656962404390442652568878786977828228248561298383701476482080525730492652521580535096)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297422760703314519340654668,2416716484893934514337260675180,19797771191084108875880385015357549,769331914433486919740329897470365789629187964227821692,2466199027616472814692344635517,1822452069906255648387078725759,422944693210774458842627367548950904547602152225924429409550737537,18498547963760391418614599689314435,494463942418609938515959940,279289021235262444668559495,275666523384999464892768393,2525699947904541684425098731658,3842681952546502449131768651915,2466253429278373500602956259500,30830500685095895032000235791360308,85080895838114635599865763428180500790,11463808174192793200186043321391071292457066807,3464754695844962729362424702203830771635534059594366333002164909515067,473913089847716669783810364,2525699946428766116524559081790,6302331125540261369468402812706417221563350974671535612223,291384329783294536016404802,461828554846766162560098628,157531368190063205750144068224021045573,769333010827323881567777379133804408623082187389280586,2693850619857224027070871642444,12750672029338735358928113018434374439939397533260792954721040107267047779552122492053402564108630,301050571432061099081245015,3723878398533872686337485447513,2991036027539935419265994400090,3644650234838854613822638235996,3464723423222727035131643544321070072907580966159436840867830136185181,3464754697251131630728730871389895538240657504161688329406604782215520,3109815400085126236027799544161,285341177433676756256203106,855666709243065055706671161564805228834784445929803323752727279135553743853688080086810538759089746551148,2773169452988929417928004313456,232516966667275546793977581004397771800817552770238887623299000327072226484595,3525789855851890215112350802294,3783299521305122741461758976376,28383014283040579871798423915702665057642928000042757670190430382631035257,2466271568626570575566047322490,295010370147117773816504700,4209143639198070324807473799549,28383014320887787365554454528971458040560322505587086581227593147890147712,19392321024681940533982130241675649,4120007120223468589942800851330,28042221911050895466884,28383014283040579871798423915078184285774738945327784732886841470497202565,78947133719415956552302080136618782624061943446113653570544006,80554071763674946827844042228959945226584146439896446405845384,81357540785804441965615023275130526527845247936787842823496073,81960142552401563318943259059758462578751854365953970756919690,79549735486013077905630315921246718674968549875279781503967627,80554071763674946827844042228959945301544926746394027026030988,81357540785804441965615023275130526602806028243285423443681677,78143664697286461414531099090448201397761622255719837773078926,78947133719415956552302080136618782699022723752611234190729615,82161009807933937103386004321301107829106349433679239241146768,79750602741545451690073061182789363925323044943005049988194705,127825732548753021196304492443315917401744833068918764663371172034484101223075976430428562,2379065194944430587212152088707202181080368903632653887687378404258597382016672147,25317308753661962583200335631159956987337602575713125450856116346749122310668432908692,232513653006668430309772688716705838156399502661207609089224404887558223503766,232513653006668430309772688716705615148926910994270749494332334146791674159511,81960142552401563318943259059758581429460910621039149307928984,25560142365190178717065268369512896849206401956627193209343546883085988253657578283418,28383014283040579871798423915078206066504677916573359391801500020995400091,673062992346594812750938147400098675900555589986624634234127720860,370025925411832312810450676644105926081239710222004314904857456178721938678174,15603727117767702782752013237905642956965560352373912830308345778090099101802046824863,78947133719415956552302080136618782699022723806639036556386722,28383014283040579871798423915078206074481019546020141843448908790051840419,127825732548753021196304492445726716861827972336774761964802102496358269343934678068044196,28383014283040579871798423915613505634324163776022059059918375908276380070,15603727117767702782752013238077318379425417764260403661186931886184383323612270240167,15603727117767702782752013237709450598641202071461863907680915475880969342883329089960,302264220284781502168408489,295009779797226828402893227,56377825827973983314348,422941679686894249746340648513692558440018459128602556927744418221,25962752060549764244564007510253999,308303093241988962637881776,3179318973047246229543753097650,51628402221541509555806187300370594455238969564344565118017974,232513653006668430309772688715244247316072517226603084184361312835812230046135,2525685431496448285460955177401,2525695102903041231291102732730,20690494282981713766736715936539067,1901697158710196192870086943164,232513653006668430309772688715243979647242432691000794465052716445392301138365,25962752079892577376419072032874942,25962752096824622490822376517247424,302266286590360128392077761,32765309057824266592707,253900693147267739824005572,17525824359297684404573137770521029,2139382853850607218198875578822,2228553225847157128277437030855,28383337892911170375847286406138231607108145770885270195410743962008691151,7700179565895803602597160531975787409164541011238652617169,1257883702847407272653900194258,6302367044866001893176411167831842595441538613366893191635,2466273990020326920764349260244,1822460534305670535827316449749,422939870998868046280718206093880137336583827300647825222924378589,275662537807307869108642270,4040782583748739252703300100576,19064343256810397136178317618571710586231041986769822893964232864783479672613114094052,3464731657976832938007070682094942110259427190769030014526165620236774,6302295193059266303199662411775550264621448613240868577768,653316937658740340245078517209410469365382903590655204308965073386,1822468996195931855299094815211,51628794648163794719595117024152773194213118319920238879449581,769323144932850535317714984448308905876958098216067566,2287928407223778674625622417903,25962682755250377395123677681918448,3549170796561998323,84415876746691316183847136778507493876,2129479336930903436314551296502,302264220284781517737894391,3179170265873301733925773255161,1742414550712721594074165112785976624685564,28383337896202179490489698490492825911786948471077092616953481622768198143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 64491047002859478981259697707135135092330132852548560366417028194268708707999068645311618880262718554756659530757206545175007636748256798362351015160374110963852750223535037795841144035744017951951909227458994960076505033224003587479832001323063583463348181828146760924722980329605563705046811635158276380692999511441096439161485077757317610788661596728263978367994244269366894085768469072113286784725915519093715883628636506856301380733205363825434350009517728804931844065026999123445202572716546537516703007704036116746172266683034378268840830153614603877264477209377485358075767253237320053561451378102067003644361855814532625159492458233575953343996205791340986352903062004976017071087497720235886680760814714689646727396627192540501820537970954781533732040086415842865406886659329188480736639515742583276457291738720334609489298306027003819017749300577045326486688141268795540695296844595590988745238454519120463288534323392364761919005577790803867785684653897545476961509202401217090171817084303054663887027888714938925408528560826273890027175717675272897441415438018791595324991128272176735665241111144908198066612303680881441382074808263761582943578486068291772274961384088582207285218942823925616984999476728511351207355380189345481947371868196376812617515420873837212189317288357082149031887675878295405723270439753379188894719622164873163655398163837268110715435317764010404181401186454491571006580107993862332658766749742891548835378800756639914688163781422809273831220968890936883421141248241680495356010723111601198707208972401263736323755545641683481334235304773055621179817358269486330962475163124736263240716197790437972998172814541257061131382612120218673449949066103344192380398578997788747505273145659736535540402716445385081812945553527471444592430529466949359305924421419117184686367210577260413998324735563756782472484272361691314349052144432142671032677532987801936253279886692899623421223987369416816025053749106094096125507351089058161485386281200884966073200680342137393120661162330206190315301596797274826270608337408252476242396617371641650841204513935820632638457369064959595224486673381726348374071156573552711089522694453936524258335907288830121097614736759304550360409787054813890894133218547899737140169530025473096056052742486443492979613251262484118457628399856653737086496264444901966062342109274776797698549006261584378572463240204679123362303320428530296694463357913955352154837323568941219457348425827667797144588447607588722325569947416553116542711381712581901314029777889435334209032180887073477882169679599850757582174664367895062733023440835662223798509068751990714716144475362172447795054809148543064914277435718330255055789912839706434776392178789698539339256937166938963140390030496044653098217961744707022159853205943510134952274188842568310125656414250740865418635769158851238805869221949195978344007712452194597993622011442934025554143422401137992912760842398809933319597054113951955498209846321622815859536281706429512282583473091293286853603730396774960519745337916470284244557483455832970225230716195347240282796075273565989954248657944854817791275240863246081883449142244511300408469143948420730265683343396600114213178391171840296139842489054834982859621896940697869837563014827541268779074675843345877798871495494029960353)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628990807584987294363666926441038148920256730382505140953602,855683115325929334906282436154762423266536087800478432541353740529345523078883801201456594079520995353107,513810151120622790387409428,27156904261108635738646,365111831775401148487541272,370025925411832312810450676644105926064898177915440052267420965994233302557210,6302367041941392948524763023362080010641070804675245515308,299847252377682208361980461,422945898169087399477187626746867195002095348376613945961000346179,5575817906910601542046142820508365289637421636,28383418756296126205514752677925362820136207989015568684961927312862224969,422942081519592792567447307246242234849221431478002123014397108810,276870284008211258962715213,3464772797801262163986425432406110848010486671126059311327387323867732,308310915688428876219195989,28383014283040579871798423915613505634326111154776539676882201535790129750,3464748114429457855680726885890667411548774520441160012146160935772768,769324972166861586568298179056594736593846055432757857,2416677798529620899475105620580,422939871660915100497637345924360295927980460199043676294417359462,422939870998868046646718139775227845628546925624528729766630924904,422939870998868046646718167002469902976680989908046016402574156394,696981374102753636903678039636835883295341,422944692965566191010657595415666632128682283665331238148081328751,2297839180797813474023931683440,28383122182071037066338081062911813125706350654147195530792443500572320373,3464762922563397512013020917052003756991746793568606705666156116976250,229721734285345357396648572,28383014283040579871798423915078086256536194500954201778828646621594657406,422944692695727235353107311475340047081437440642599841882759897727,28383014283040579871798423915613462054918085188723903089735491630393401984,224885882351841613845144193,156864482116617381428104144986404594307,1279411784298598594230070532805531943668520688067046593722349217474587509404739283691684176527,696981374102753636903678039636835883819664,304674839881480786272723601,295010370093037180666094226,297428959638095574791594659,232513653006668430309772688716705838156394183477138990773940262404861376799418,2337507670653596706383847400123,299849025210910246934717134,37635645818847963882192,1881890116753464543982989550290,85080734133499023252970383310095786708,422944090093972612314936315057584275204479786329956433209276637934,1339477687952348573314135263423912822514415,27452052210247781720816,422945898169087399477187626745537642388719146587800452727053755121,51628672060497167106188130942876672339606028237713243804934899,304682955638128525574447861,422944090363799593889259665689484942946423266698225511421850297132,6302385000873512470659821423324810148291070146798704534328,232516966478537812341786669430776203290774905054194248306175766563220092101528,28383418741484375649813042186901775423760955140029015164673084326277424025,28383014283040579871798423916817767658435484206530143650406548665093333943,316485694883790014936142314824416273127061742898345449871317773012866182300335878317429870686265240037192840541676492,28383418741484375649813042186901780869608053870829346451570610294849151952,3464772796395093211736843633316661477402997808651670120916212799382491,28383014283040579871813394078312102553652916262139076331858264938781615071,28383014320887787365554456356383962163028979332325681109928609458783298544,70272939726874676870597850207807083433749196809391271389195323056288535566457035719332630549045748735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 176768389122110259137125609124308623269848856893233493911287321928668249332871184670444599547365703615602522336217507515626448038365988714757022900603798660217551504677383799132635020526741285537296812501993961906190270070220645394736924911712857882141783930297618420929927101694736799634112360867593394567467039476924606142575183437869719288859336755991768386802305031068157069413072742505286703813767928696080473276127980178477607534265637042973336349809540455092604554768066080785054221305920284326123805129240766857569606137859460739355461973593214603633404486950274537683812168324078717485307277694813370287723617818276868873094405747023434236356522375101684050148412920628768145274710154125578659177344701740793235584208512062210217603193817109252708450375187770161924515370630271025380857141351944596229995069739266127556056682578736169458266349121667358972076592187310493988757778127017391507710234662379299055464172060072472005655715821508067200620973315994223847251987641280175316858476256577914254769040733668550389728201301433489953931782236279107605210801949198608876328488341062064350820703588904087520217557641244359074616836140964287450276850597699641965529832475777213320902971684193574938372463589077440532646723827926251321264634453318094658172007782019035331822914861867790494539028964228753970131397044056225136340451622186871004546342316593335674462224662270528394568392362479841982943981001071673695557978912560644659167633840478265407863234514780868191184785087869894288342497295642597253504615548768307057383361972864854160303993629814136856980560684340011149162777167192261828733664268665581086069541892729817255257405286600461571862304546608278165192244005835698911728286364034641074536644304503491546118350593895848556046505924819092544016662065870870456147917301905974817819575666531795663522689625218123268461550335607171995648735448011371412683925173339624583499341438408801167484832529137460032056267062261240549175897913859370419254709607599688983593591404766012083726247974515101795870492177001734660462802835969950261729625881572427112610614044490292801445785205123471267060409696429712899517113640073141586050996516900831082724903173294459129360135461555334523185371971387622418671237573476585802392415385980843524923672561340602453162802116257759394117480418190124821702129707865155726521932638306801688185928966607858386270837567519392003215086380600972642767343908791336355934868528311750147709431046238192403639089225259133569768566456656835927882209979121266571997703854502163667971778590367722818953119366806051237641447862509462110275188155797895736507252015829756428488299431158799733575266525755542023779143287156952943521255113643572466750518745151241752387294093060266611979462031334500970601048604936233541035469347538531510901083894630828786613827057418203115457794512565098440101014898999514457507332053577240471105512389213308662860006773657443138439763903384687166799237090014799374914119548957364626145265057578254152427926779124010431587844252569890760949470991458607743321204981763868)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1904754563283165621306679926545541210505668466574394486419849958169443390096417909,2466261898547962999687217292572,3464762922563397512013020917068337310766260636664075508551463078339869,3464762922563422040921871626509410700405829403799059991844900853654815,20852842771290977060072776491050275,15603727117767702782752013238077318379425417764259074352031794367246602072930990105892,422945898169099385252249198291760766780372318658892540434907014439,37193103907133142902062,1881890116605854540605524747589,15603949491956593102409499509094955127319344569307222821269072473189610055607019513178,18255901968510612569890536055547240,3763492480381408787072150283707,3763492480381246578311063053757,79750602741545451690073061182789363943458555730895337655772607,29856974723799454256633254908503488,85080734143412216745436372754591000004,3464772798604902825616497549729224041364071932242189393700085159962066,6302310171990930122627967532934701219561296916949622990291,1881890118967272017603240437204,3464772798604902825616497549729224041364071932243813679956091112531414,224886768011729934823007703,3437801330995174035040605406216316954946191936345992252999030390171112,8578361952818326647481179469928183963656845966285325300799873189664185769396451627819568347260397,11062411092174306101507333247591457645662971375,127827554238119267418497259384091264730168630507687698253562039110074259638193283711378942,28383418759587135369197022069943750097235884592900408145160503962627352063]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1009809544335300599337724869387435394969944060166653880635945690753219527103374303094889254148721489847706923891552401236259537594099835699751753866124909246074946211600409948126794174752561118622965819260161094746772243771865299840216355339196782194907166732843390875936505098008581879219831743748409349879340638058511591642021801177381722860594089318248986487282131557690904609345198946639432514033842600378788606052867502184650846244781121191168993386941630760339881615164998475786513050208236143648129212329040473767722159510308940122039709812482709165190745729334144779164025373819351177481151182378289991021104431773385575068227489387083444661699004096025838369649918832547381996068116653965748999624944033175906230234507944882987272422078649191443313840218787054806761410972087022746877100320776363501513510920801703923482844231248316522361899622446184294238692420112603596731391435869269567561818021348742573966460529882514051097049969904567056105809818027430149211668314205453076711704596423444894964892945666475298007345916381964462259605850132471092315480812096636532422099089436964838762115477413752949953806174451353739388493715492104139253506277978278682610968107909687456044778302801821124404062178644137798462385161989952508323478826457714727301190398036724587968478797590076194246457352309127487243353647364561104564858917734182143329178127500314484914103826257705126357590394385648499713740860000757399967515209864532873576673141412133264704567363240361476374440910976081986266940608155145498115828663569400942506081995565520912721361190082799853611628401791667934759165149612818323751304914228834665355445469753314887720684270784471983198535797861039950761786412605913492930115216903976666871363274974461597077639517306800578278030685058984753317624369976414861143649239617694496246240971283201428642511097450335945791377345362091626218146901464402472513835124346026421057852986853579722563783753766116493995573052331299816358586755040002614450560732650512709158614394424845287909424308760181417331853540918959436509641442708577854398978202773036500403995756866956242242787414136364785793739868807749285658932853658472015965752636629476477773350630295114704510910556637998067748519647884664790014518859141796259702498559055103778286814951670938469017953648982694608658592782096943450919616057896102263406923716886304106765415577706933187488513648832094949480274733263599896531715991728195861123823134698536619809576444489161220631767352076383817574698117476060967753743834053410494159931907709920575753963526617652191827080506511354849798722927262932106631042602126038565546573785490123450646631126159015601596126669353481287076227296905681473606214799614906240225588376722832654156047027905721080617881064640349614647266420250610708909478688854543690570770736249323804145523633829406415548260800082620454129248179615515769129113532764087678739255260360963310060848232)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [85080734133499023252970383310096311851,769334107756166345438479636881870881719113851038606907,3464723423423667859434560742405444263490307728396744771304261458208338,6302385009644127964635081727525808762434387292503785481847,304685908125993219816990330,304685907621590061551494788,304675872592813963555415698,3464757986049750077303745116924140075208614392113768188473617145013912,51629137972070318842180036749381185194314598027500348142528212,29856974723800339790466972788238038,304677201136762222947215063,307104350277216626987247321,4715961795757576355387624707678420671387375578667649041291407901775119707733041129542088289575111150553737007,3464723423423667859434926742322765468644418671334418320834033305921403,3464762922563422040921871626509410699919021862750477052543569243809672,51628770161163868880666624214674621912700124201316782666164105,10304702155319186526508251350574989,502931884887518183662233488,422942081593164555536043083462755351163451314961609754473454249876,307092691520710050530142102,3050424501049752415786249103255,307092691520710045159008152,51628966332569741862627900614514144359686032728718663579084700,3464761277058840190806612985238288850507426176587882675432729116682148,51629113407227160305423529348661707558000139628710997741938597,90621398088712537894644787133600493947779548194728,51629113407227160305423523366567819056976464519492725802149802,28383337861639352418407671639598098739813924222471336409931977747063580606,3464748115232804158426488713761706006596480560124825454550168420755397,6302367045962306723140814033451549871391326316654553868232,1904751845430627781097657865976235884489272982377534479603069293981587504445466592,422944692818434633311355639868907885752022016006666753886874118114,232516856266315336370641665711568086308006065229087401403800137079107836192757,769331914790320644914650150567816146410074002523826172,2327171338182148142373283280887831545817410056330234296111135619911558145722984447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 934604640525841691865353338524116971034208591544350599040699689940917768456086175828957092124165795007262755074950202458692920974051351824475153673768752836569653345933905371618682215472733386785299256068359756565153876634037851385573164210714108901571121187762134293085709782592515817549325056042037777281930021278647332436347288956698959504808570816344166373057603154185379262101943613660223167714023866376720845241147261820296679450317472007059841631863432460480138139507697060208014904472394589589090235566999036262673420585765800343440259054888884288316449124126237774780127372359360238325351260247946716532540109377310925880131826543741176135669793847885387438948545661089203673199359096941076008664799640965634846575852738958487413818822050924451531777083440730729742684518159902491395445559743770261314082351817864647561896349694208080707781598792296175576175966100199893828705910323026629173834949773259977696018234830569113747180005492684867999623166678532159153470084417343953593942642218267862164175775672164144102485388053632160669599876442625210392480330687636136691069713910385473886838479499856941830180384640014745441450923963669158957050023094110070035792429613473512482704875892048259081901243979582701832958260417937140560460313382006230693601845296105611055477810359551012717932730354497052367072658524087954415474264318419192429001977261619843036593522930095243836066790300079299372825905745045974850734229979036263207674980865672712301187937557028310159310308889549080457878261656171162554383175223766297284572928729413961160696677642522482878906638499088328244906775397484187393506075556814442465479725692257581390959663023777921249313785148945028129798580101807741491849492037280591469292529969611423908759384597959299598173444318401468486879202584031471666547413958823601642542936333077163266097188628828645817301508992764334241640821791573441881169494355583156501105266565817961870666707863262937375578547588107549156025733502944334969870054690804846587949866843651186224800205719169256382479628316130641028502570071802462505970663887111118875310239875669007701994067665916641262796737901212085040777648676434141376554544661854762710734687504223324382346236125996089950807223728610990828453511244934710470031886132965778334185206360187865031688646232899876220753072303831299821016366604580707499996443581379331621999498344333219187805082344076693863770175479216956157709881824541907007882961791652010102805661638210989768882864809726795826362331283786662080305190196516132177625305827999308812336633432022684358899799709617780558973405307720675527773785956442130752504573029597920542045855356326210697337673343008740045244939893668957648707096581445099138304791157450454675063933964471496353468772991599673299358816184503457199969970232041259425647496146238284981579275114636935026811575643319594613619519958723601297859562806391272334787128111630496380619332389154144728380814481061344487442949)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [189993080213545480931078729762318987675634118162930864680390566878349787169890915308677153,3464723423222727038129914688790119448328066119480422853068895651506210,422944692695727235353107327811552520975765611677291481663572158585,696981371100481597020858298937996871641210,299841054757941240663943432,20121962888672446874397580663236892,51628770161163868880666624214674621918745049240036394449250604,10304702164991035156720726702827822,696981372966463282975253967034955984939311,28383405305941874637447654886721011665035306286167341842848498684852971850,10304672454430092307594128318245196,1904778083551291951158875192282301369453301516853026716792926994709847284125018533,51628770161163868880666624214674621912700124201299190480120267,422945697032004897222029525201647841437702427641079319496083515857,27451998048306876819923,4050648616736010502889529747924,422944693210810377437840303270719892459493746106208113950249593301,939963325915015088207661197750950611470280885160520150,3464762923568616516086625446483813028939211524550324011963036110039511,8578239701314639876475276497581127831677907596961597232265308076303045105463555798604450127817203,769324241415890456671393607464410216298553788794677748,1556478519935267303015532144014363535849321477548386198218546678375623572961674321276883380735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5394913088841007734759739520826627643308631812056675323493898599206606028373617742649391990672373849983273512431283831533558508573773489509167003700171785440500103438844097535924166394999529039282339859110555660188793415457039246748876134608561076490811197801151647784034883940674171467959075068641455879455882736779996981773787498439019421477089286826545022920505737046901248467974726941945787358941889627542305881161903990156611376642995388394026678082241573722658651206720638321869525154946911909176634546922586060238535144953019160733055367240087634426633387750501812107901855051503832255065842748923452375346241605829130313295898463044004531346090345134787683659601995243154204472094433484582828844872340932284719066065992330236081699873437942339062023867298763604005957794334196798255874316824245892711103603488387571010900748312712946425339105292342343526187184719171190135886741226638270953972567330273984630794723907531974791229652922161639035216075142713036578711460499414186263694217824311121332364511127902010359080909909783312900759294426722697018268890135104199922426168615701598897774701015443697355707873827897730172375856871531545584966233960970540626048589283974475203903820371452294748486797717897368063144211603111823057886271284038926083953386172414217348781350561198632935270702684499115721659724204895553306758133805990798968733025570228825213159780355634809687120601385463561472522675676380959540912492236195565402032400282474958107218062926898976561135132679227603545063904515445446303066233859378653183029799296523116089941448232164227815175747951996362897203363121498629215156094047800188351619916540380047198977224085572865167502924962999766678969198142426864511952335894916203917377530919509082830513182111564637937614567848160046877581806756773318467511606759158929512235662700360515244376378707090163807078117504008472870443845729931828303943367749745345697657665232345978051991550782549745932515440184949613315427316050308881962233254543179784480325313507971263480399187128005856972154596030844053445933015044737291156612909938382361273449290993903831849680757992421430657486654283834590333957045560344787369428961083656614116898471375336191820983241207455282750160121190827511520136723844163414565554417695958389953939474313900783308871307552449413158951779558569198253117920790040342360767169333259635480065916446088683663592948935038688033895400550351016586374165482222670812743207879455218707387786334424918519272219375550107598822144881779892151557351953009860714207115460272079598782909686815140131859728047201522868532728640231072188853330273359406184041089692012361607711691664959600870713411572416642028274065047317720394749474511646049390098950320965384202290781278109932092617716563978743018393818822997931914961793155139872795588178624358659609820221248262069403011818230190536287479586126212022406845)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232516856266275837029971188832384081397045602400332441793593090507116402453098,2456268906358843221427883911823,422939870998868046281208887855032971221711023637967094100369222289,2456364414598060119278678223508,279288873571240062810696341,4107749086650346135,27451998048306876820121,6302295193059266303192351008692291595237082391386411903642,4107678717906168476,769330818173258445734606792348369016684395542980471454,2337507670653596726175056702111,22716853391916786698027702912461473,224885735786915266647894693,257528356446190115055905446,2515715418195888909033221860007,769323143683992468651734593412124712689448404756343464,72450228210301701258760147431847209653,297422760919513692418058934,6899533748551665630101389802043063430583667700746712973751470713499618522267201154737109681715859169376152251,24103563134514417399026236673816704744434060396157174814522340710629068193434301573823,769327164419165118477230054462669772008950566627846848,22717170354137377332263135310162625,37635303532075701676740,377257298732727208483224148022531822135114708180921157742988522992935580674757,35126762546024131373766,31731696813386354174663,93911918172426840770473627287764543231846365145800,28485069849815329581769,33208012896797813877450,276877220704646869425498827,272040041650622666780879564,287751354254497071139171021,272037974534283957713119950,308310325320560923475389135,499298908349729660140628688,301049538270257989645085393,301054999191141112865401554,51628672060497167061455970122832304058742850522214851637816019,221258367852090647583959764,308303093242002159461673685,259946060457416992473524950,295004613916182279050865367,459410260233429169751370456,51628990840523216676105663502888993179770786580238425262533337,1257898213499882300444222696154,6302316158301502689404237478293562445030600246757867006683,6302295193059266303198997473140222003439770631866405366492,3169280050826692272139925957341,769334106551942440266091482339454363805060069384923870,51628990807583891034314857357829595590995781328442357871684319,93911516562987361895924069313182512975772736957152,2228556856757407233812298640098,10142413177600879592782470374501091,10142413177599551355144972179090148,10304702149267915897954249730960101,10385831787685474004658636735687398,7302192384999163925776390898789095,10385851542738455350496855082740456,8276074915343750101992632363330281,10142403264407387126731452154260202,232513653006668430309772688717802142790338661734140057133692703535465224153836,257528356446190115056691949,422940876217875114502816245372917738068777733248172609189449181934,83086648671663730686843616574586759919,422944692695730229604720652083716311672514220731959731001260124912,83086648671663730686843616574586235633,28383014283040579871798423915613505634325461850236692766825508532358687474,1904751845430627781097657865976235153738454316926318796390085361708917459471510259,22828642209829015566816297146205527126889848428423295735118537830741290704727611484916,207399393309998797481577149490462367646260337072800570273104724530509543665773915343563511,1257893376615147437720800996101,6302367045962395947923605986226948892095025004125871287047,37635591797640520968968,6302295193059266303200327269162351921748973675778556701450,93911516628323570430265508289733217113677648767756,422941478819713548814283114840067675804569349550494835297035365134,51628917247798294980879800273837716597383049107178238737001232,422945897899335259575905397094856501063465280266273141854758644498,302264220266747311642553107,297428516934256595875506964,3763488853160777663870545046293,223678285706797924922174230,422939871023396955497427580848617647506116955202783619661727935262,33509056384279156327638075193305887,28383405299359856408162830718413367148315271921883243532615084464802114410,308311063262366074879847276,232516966640297492344690508201336100111405946801811085745367744641025382296456,8578361954808348153240464020619715776072144097806827335664430434875741472203119933481728905456542,216640769407049548430414943907079282855276029633983232183445273630267212343542628763214694881521395683853553946972250376094493695]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 187143078318253570250569274852198086840046127254628359761500025646352387057746096460552915574055514776933391756796709990434638246891475250036485175309242063968801200892489301203517431893703774909633024733265560159140487500797059128754353626692457993877011410167024714468345735438950640821891281083500354041402671446492565083681936167147948471909556891315025026807884897607757331263289587072683842818478650144061487452302157578383305920263265812532400681576878807276969397250997881450990157815025249733534899664793315653799657286455109922210999486422673402111086300717617569557013642865036347311011311386161864425860318645454137928418332927226402694164170397132662315842285622143458210976024069540265721272157038374355697379296368062919288995703437549027842847535052054280114837948332651534845773876659340682385823365467303697960257608853934496310903579289750099460612885013792539477665053878942298686647253242096252498669274819065432605228316545009404848937923910760158508454848744823156863161722588403553731006153012269932131903484659774585538449853104162686524564881214923275297563561714023635290193421429764276720151055513777255524344067480433724967118104785087659818421150517713571249218585227560238796812467078581825718734445747842280328783537709442034806172173532198693638294109615430378692786758617314347869905433752953812137890121169793683388086488464920307816082514423998143527673571570811758802682951792104751540379825261281708297345017930140243065564375099995360155363881672064492014153712888710802409507703738532227695852773952314329048260579411912695395876999456569456029336927809625947431209300275973265369857230512586551810689957059346103973196960276453056024152594526812522463209715465156220401198821363418301076877573894600590576220468075779457896697198111430873782163930881126278778578414415665793830280731959777382537143575985338226184464363506779413619264341814165412441049207532671712838498248502371787399922591404464730360705013172112731995950452399101324531236959253090362063765855219903830333259302692119581758478292311365354233959066356667136715394421483820840105285779271574292172391022564834293095814787662970609358328002804217792433759258352339356763697043142522378786252786830658870480735076448685972947422427964813601682861190921744066718907085007960556493434499051825067471451906209457455299098523923429496905576984283395284058540281189359464604857814173485729275237562381330811387707552743786384538069432958376487294043261180267139945787628997439472117877841520421154363215662964561742333307413470195829115936668177522012474727384093339793079102809759475164609786741397599967161798136449786333637898594899859506563066012063730816091878652350536483745504018338232183318912079838890158506227130970426123017067386397846657954035770836612534036041848446751023742529973825310420426007693074269336563424751757530546492009832394501168513573732137993681789762500532084417802907118112940414070668593989056633533588010146936077191395275563909037128145283336526323825910516700577719990558812987548063364895546322735644851984249656920929204006223781875191197826340406833128167694472825439360663135466567719032548603575011996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28383324381666018843087775767502989580107383115039575500017302727938026520,25560520339521447072796790452676100589355733045840366936878899031936624855797435935769,2545513032424336043826134101018,2268149173217337386396398955547,37192960029470453771293,232513653006668430309772688712320664162153164743580037053544661454212569443358,28337441763843861490720,2466273990020326973540907396137,5149968548853448087524768800466336656951495453456585930833270789057589,3464762926782958629930450813336504094969862396826820490147578089188594,23192514674505063590219571504189329550248305434365049225300839801292303955812515097995,51628990807583891034314859352158416622503726507550408296508884,9343050673605217109264567979403348824337679015213107719646,51628990807583891034314858687382159453216576692255300146048491,422944692695727235353107349586965142206733468076136209460646784497,3464771150086184118042866182684112626830981936821313519622181331676671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26892295259083357650170894539160190349616384462064029389134268685754950707577867742002770968614359425304024149854500818876195553480516320548367623415292626783046148279490411951167405005771406725992289816891679123898091005547174318961610047128095767991915701403251280610430668924885237977363414851405060405570362513849534260977978826875471132183269829446506990595387894056602342672074102185083779927848930988399317043458479862761580692404380887209561579620417354066271181289490172801102061985232788532123505085160457756492408694638632844082136447535429210501909621011884889050328632983220448107256106075025794297777972300665280359478516560593033108291937527475890169328039231161367963785331942066124964276952323645712237652878363356524730933915325321988402909770535486362712568663315636082607639736680269923785287200075565227812823496254214894764366296691148830229125228728809863079626094304295691223170597659234696122542211307784993488113599296870931206825699538195024116917970011925962928550888773874030593542518301594981752114083070520309779439941094842268988982939282718901791323919759985619935920138098352624038498068870137385870149239551183789645269601585533831716020455883394092758335519722932015191398330522612267119610104909924433375493045288379060498722863654377853358820329396624020840713991814696200304997296398364664498719876064439628412138714194515839702536498323379990439012847418950588238798064600566629830751530624003863269404656720210685664201922647389221231577259515606610204123056835362513199045161294190919075769667397000451349384602889929341227254089088048163048491256184573907144222339294948179583630434068879898617638638269131981279947839979792693653734785235552961480758024477873194403227285120179395243127364258082977405855027164088959370716781114298563125943930215429830168453726080692794464301318985312060437455484813697048627031332779088961023619167049371555033493156159508993053592974054416863571817253701501845715103107676878614751370385645195857442442863295442506548869894087691630258943606287198257119421658851211095454301705910091313466445541906959933153590681276427081960609549379350895073810876658765954136871510827240792215156288213445946693733002373756421770040837074395406269651849375670660343586075810162527221939510728478247167603930957338295859728166005606836467592930395412746907867672317112842324897923023702419647961780343974576585518712968045424306806963559307152155676204674246686035233960903253677908402318682649653092037083595271218156547435572325170411945860750487457545004692008856173486119269508158378213160109133504437719685701280601612544520471540396785389529864333275966787316156644619581281278812927328404374688332135250469641792596605427230386409461578761565488282611441232394725525113082075639282739314868887877210945682424250829365178444949373225767220537933207882979304)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696981374102753636903678039636833735814661,422944693161734599706436076758255123754956807845396600009373658631,28383337892912577255793658599863303977375052570927408543111711183013817868,276870726730069027991957092,301058835699517911549029996,422945898463326543323438287554992569586825721301602517806006808185,37488251812315718528643,1267801731894731082500184092293,301051014171944261736050313,232141209364057107346566840,307103759981399656179084992,6302367041942775741733043008354683952491625947690920455880,110348280337824833009084591246181799307020939505380,5709671415985387303434368606771769558005460754,28383014283040579871798423915078206074481587493112797491887714482696433530,769323143683992468651734593404871157393458258861371259,696982703330828668123036808334367241252733,10385792121617012428144619381632895,3109852884902137712962876288999,51629064403302333592046331951510382998512645027048946960576488,769323143683992468651734593404871157879847018617384959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 81886337729367851939378109840067090587514462892402099443077026325893563871122414434689685830300733319243693222819426845354808675253547449396123105274084631824131848698627291864311098055643411565767503060340222365703349291244821931377294101691140041209136175012321658546491931199293200979928320737384497844049963023276863833734333524218386280046681310126177304312583279580960388925315180946104571992478264584626931814083474752326627272632158811064287256810209736655353215628839762798519307291749022469939325435355310528490335181617319603277623592388538037958276120388450959451840072134554252635432925344357440334071433599586366970969960667736185336712093615915522968914189174670401127698305638862028096658276756718106517474072559823083220711096684343423835562936762643492606751863026950181019511035696323981311437583126008078589262359848332730430008942983358617124590420270413945096061425897116291417060743357736406460179291453357580603313601185147140011573291974987427816125045936539091957909989416159824609207107526096113679091901573036279128740695311333770633321716432377323686225196990001714756773215209222860685977912619150965592710937324173554919639026198778229190757075304709811771375958713163240817310140373780955661544714420619523626623105130424808873738901714977151783119932939103641354888820442490270784894517793961853618300898287546333273261453040727324771351914339331452572908902236090934726461668403940149525948561202704120727143296510084326948664284609811928348216479484280746241753295276140485665212548258496555818592441392440624497206003759380298108926687453024841857249203663402237390650424207059642075015803529653816760927414347049001090172328655123311793938074339269255548456534606838058268333221060272233359586235261798803300837138521343311140782034606265346083933029880271633156425281008498757849707435607016315275327978625818828602366163800798694585030677100645198734275533247579238276551131319851514259912454029817030679543533980022258145974220518399098156591231919886532441216895574051845188400436884630608581259360777382191916384139369738221219702747471112783101653069623931284321916506918634179899047269532514305795588133624975276876152252809690818674582323104345726843076610688054978266211432389648386094899226434289761278155369008064095016937641776600480336293354528676602279424192776135920013878988815838624246523453178906892929474042835982110866941110264270770078258341853270969800326648436501947185037711638265622665948309491533601940697671743216803617157669509348985466744694830137839286280315385554807453065901715063352204362220298537322977269355099660069153772733590437351511131982018698832603599249150351679361740753480554635587733894727689074846320208547934106246300337463060077218173991512054331201092415058174529671895380613432282682037578225937566653614610473017264505394602789657181236815822608027826398961586181034268773084081921817997172142811811649043795648609236728612529966533414794108939853120526158861977027591844054)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696982702600533162113296851814684260577281,15603727117767702782752013237905642958062221858150539746195397644638974055761997672479,93911516562987361895963695483993061178849333882940,2297839180797813478421978198078,3723878398533872721526152507456,295011107998866309462503489,769327529794732354184749789488346271379846129346031690,422940675350691417857509891167891742940347669830673204611317641301,51628500409010813949885633851359578419764545851347228708712541,308310325320560923475488862,232139142824168157881970821,6302382013201020709179710766013708635091701260522400133277,295005056854223827994554544,232139142337788195829592292,2297839181240535336194228269300,3367348036162021218834153353464,2416680216823981986503558213881,2297893584083135722607916265750,299841940814399215719199011,232141209364116480169128239,422939871072436812805091406487480726124284617476600818724203016496,210378477620868030871777589,163514354633383330987262670050824368439,4169644408107663073605275889976,37487243005999187538235,2416681425749801598933709664592,1822459324789465032247671533906,2109692848188682590625582428500,3464762923769483846448979277705220497586623621876434749190553728332118,2139382855178826843498389614936,301049538378344382580568448,2525695110135119783458046685569,422944692818446619087487777859737627232541200953716544661574005139,257528356446190116398084500,301049538378357579942179221,51628402233515227228880645269672021963458937630402608578703777,422945897899263423847427314004456709850094224651695203294825951682,769323143683992468651409975813587013614245055500136956,2416739461273719729719708135933,51628402221541509555751737468959501937592994379657576553394686,310730685608772457247158783]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3688549937403330927336980696017412931632371167814946775970355628654472834609286396046472841915642433127105912396593878496317751734517330242685320433371522287548359318630571411951464753768676838260654245834259710011822662589885740487999865088137335606338420815762307781535554076064621751989361254800108735832074865251971301326201383665887815817292292127288362428733797152800056797709719424117220479034022236789716603398973444640858212783592520003325860291277652625368652065294668380703390916349705045930218851102425974015317773351720808720364977522667831177193369567643378419938647822275142788999871724338338071885977597401043338305117921862321039208232186247134540126880480548646860254136213210560959068562453373773371262795837015715221956304427312055845561815291092528227587236121445219274106012027722391781396174718898228038658158599732423535444532332901445396161053027790493193315312243734922303629843457069612833320288756283553891467293765477497160589509883769346495873557129497612457386658041385013838475092314004360905860858442003111181103911300431817096058091094597287906721087814790147063490558533277241934295378364044478811854848171974269572258365657190422603031460122518299523318652328647687168314452876950971466521002661789050557639992837498290061666939362891360750149145685663637601745124256328858577540462325594617868599359269919428519326550928521336912644872215536044405997876266041087928715398521034289989686203800699758807514224497162228332286073742531374822910781705804843996220829760762314171287453052852036525610434227083986016940447456569206629821270901306321044745150650350838772514891051182873609873946823981495270120525514273624820639922126794032570562298515713334165863646810396206527024742811123938001648248481418343146294632315657897622965329282245308576081269058205141155676244164888895044203844028068004580834013116316553404717805656083761846261370724445918465621434025181130199165163921898314668470796374469984558656689000188495749088459072364779463763667211568044725144919487287128149947889553823501053936592406392832691703642548315575831455904898961316572879337828269299805216877781041640558904529028150127563267007865353667829606950722623953334362723147421104943800026039366759042600804634473829228787512106217596792772244495589319453309433504008179477085216915090131046571566108575538485597310619315844839356364340683663662643492225863830875398916220945377334608369344036754187065279806085763353376753651264726676450502809120224375213609707933001641677331515015442829226587373874578777198477991619044632233121661473986869100192136255241419970163379880313628278125033084333886291364519697672857045312443522776429936265874969884376903563073908118482373746275828401541322324244719867044827037589838783824655930498297938259607521634987102160502762132281880251052748515443645005738052316098455307625608370892080517461036986086040632354837997510085976425564314692618346688561354139310516622776790430616405745113528245811924304566862308315259900482413402585288608282069919012798183085798192396869113331836059203228070089274412044146790)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3783299521305122776650426036739,422943688457640049098696133821903142763041801506674664959959773702,93911516562987361895924069313181792201901742502418,328834907061401578908135956,6302295193059266303192350765253845451366296251138560242197,297431911531520328364929561,36601799290461129060891,2297828300170289037179321856545,2525678185025909017308501946914,143571553181080818657935215054186263076,2139403409131531717223161475621,3819448341754458663,3724005336778148101696511554088,19797929608717460338546900405563948,2139403409131369572242070614573,2495919259523102728636450877999,26044763149757898079196285339710001,1257893369531489613824693940787,297423793973223811311678005,280497946928776286155485750,1904759086411651453970563561716411616774025557079186224961761750559084683350782540,1904772656681017774911153012285944789739877896223942408386717144589109778340786791,276877220794718876200481384,297423793991242609478185577,23131806249908017378415940985983555088413089932383876599603732000825750135044462293611,114733454310287781233566183637665365503833002553965,769334107711777205196569254537858447423007004139336302,680645825918269281786622906979010084647537,2357267557714295065875093500531,2047347418577496177410013833326671870898806,1017791214227927064858658581561290757905919002899264123,11348478276730874197473192940427846190742210841275587839927628201334741458581412132163658413388417,2466271569954772120498770588290,15335066606388351061102559023280773,1822468994867730253194719408774,279290349526967332749226631,2287946543324916370087401501325,3723878399419406447471489757839,3109856503562993133414639055505,37635411631660360905366,304676758396687728357290649,680607938782371800951978289745087764771482,23204007592447390921342438517289630,6179764405518017509569793132477091244125360331857520243360,3397361411195094696422617735833983615047132820984754738994722685334177,3464756340545756714456741609071171595311714788441274378754853996114600,5709671416650406979233087592160175452692427433,28383014283040579871798423915613505634323595739807392727521008791379456682,276869398456391706250457843,1904751845430627781097657865976235153738454316926075377760652493046144721494422264,93912854803703911165294374031018623550971836642079,207399393361909842794889098837862318704416445764565476063689672176985358172207732254094119,7761595871243319678591300346493684128935195435,93911516562987361896023120234131957843628744127277,2545505776507370350917084427056,3464723428646216503276645137850475157994822900661280076900146907329367,6302367041941392948524763023352176490030847054418969637867,15603942084883703689616582253318402874777019944355947192899095721016486949036397835263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3491075445038017673833950227298126430719711598633610073022381927216936442864694625953035673405512447549605437779269890613489720194866931304982339232394708173722272182290182133450619650991242376028649186409801828126232773682967952041347125087864884692595566919202423241968331480632735025685688329671733120835154313044726386377761412302371314913355138959854912879801482489214177370550807601321178736841682641360480683644219683776925945387990193186083685473585898320866350408517470986124887727391655282098553402914710947406284924578398265362608554001183934123196387550991018284641476854229724543559038501942751678843845124945867613222411848404343823414824642662123670129991414064395977253395073399124567219104713285373435733168899629362756144661630923123604785857094685717508176487658181354590778746217859925396823395453710550265768932367136127285926827413962308763893194195622554666827988307906191392995502340965847262676780448458853472849746240173407791643089807747815770919904706681314113968872794170035958431921989265681355183882045775749603202233715396113731647642527390171935467179152169124328263243368103968884308021287476709667259096941116050513497313636365076666627447334995479716793719696498102696101512905340121442755189432511311582158875536758838264457789201347767080285606095813293018728981581982122711978231538874236111526266819817158059277070331544271444507176081381071115781087505259271398120923025475616580499571035697219468360093795910415616844737574835120910439636731064460194035740703265523960209636551463692261609042819362592342950232462775030449263780693953212092415923127083320653841777342398326276761795337764053018948718044762075474469463102702649381035752138732106224981809835872183579816154785244710675723394047433582293757591844471075108645484381125998735254714264756362350148533959131647468139636167029671370526668401213131784942817308948885422137341739493929081691189901550769181999545957955352587021837165282607975219915555670291793135171463558738234417653045955513616865409155523121567543332405207852307821573188564709008883101864753163391803963989514018004159165000918235614258695874557863928170266263216900460684263526901068371906172350797080356884865890888529657595811078143253177720353750826179602906207745460948816904980147348755767937366486921959025415772835242983562416811699028719095045126481300159511346489385363963684200689443940029728607164336036947326405436479804465372889041605453518898602119878268091598500677957244798118710917564145235389374254720303621276612482176994664267984914185435825121336414129650143145216470270882496375507872897130798651145262956450817974805675326315756737045399802272185634567678645064845441311485912996522350030250525704564688519018487697278203553580701628416338739244437314042788860462047544339720954248979535632411582243550790663278201255947615429702087111808581253784262259050321231637465783620329783639980928060211004928791988291396648991335973509950988798744250869339641927896374106341577153097729518758244469717921220592)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28383337896205997047350395755144198078526007885995420612921353288128279641,93912587194761528797816675602399351770633764877455,422945295297493832474460634266606235919310308195091867906688169112,1904751845430627781098662570175557892372097921071699032684993358609496982331897012,33751187473852994732888147575354560,139587411930068609250613388788700570530978890495172,6302295197078574244492329401633501561307577085045018867117,51628402221541509600429459757410183411337388073215684336465371,28383014283040579896360263323267178420359142205487496204508377279548372479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 453473203415073964392171558059622016752951445846315836448039327598936576389378369963425200862561567360001876833888374774030312236817808936936909936959230291924718548329315995574225936526365888039569938499138170159239640613747150879503089629040866771493462247723795217408352264045098069184937546538915848109681699166989701105097718826907458413596383743427533724584924247285702520637111180185925967485717626038164673768490877316879697768207052314950770115149045648786495770125798725905438566366183464386846685221888196883441980053403348009200677877398358698047595073143273993901296480617207375923355015061339944614836302970403905682625817881471818678477201219308807949078267648826201192125135354045404190433068908989106041571785570051916096872958546762454429524187830027150531536313935153898376498967907825697853984929425814241243422371812051440606457428889243110938912709544263403598971547615003565095933384788887845507580179672665202643708543294273841897472486610767770660813028425332350774848813642186685300989475053123725816999028279452600233459986439929370129871995364902075311374000417507727676875247209485196207651142824374359908452029856268761921212837511385096211950703828680557309417655633075556124591594998459488453765038598696461494693258602212052891923755932349978648115062449880152675722513773110242822091820031596499214373499684744596969686861582968723960942996529420632176031363219626948819379572364777884938593766782491948108242795769995338043011292951029593300889003492294790811112184409011043326397509982114551227270210871202657856723065096750774432993358362307644291624586902097198370633934372154727628263048017263962386854453287463884673692441412862380952003081495713792625235889282768883659570247531708334793086255034011148331115488515701920642366481043623763368656058822121148961985121405077890251832860364225883592354314540787406822285503840335044810844889122082975260221765629455243653576238819300901184958751484294327730354935845449316758114672928658905869038806000420046148427669670489865813232030636532971025601858026009852464548995225053578834243390325027553311159997202602345623093570574926256008727956682025271254114393362041594241282663905245603998066765989073244356072008310030107094849845683873699337065078992985398108536479466686286513127356290738162156941721311808507353403661336280005315826561275895502372511957863333946563147473291038280280630966345031236998796374531621003048411749735625620946143092679466196872890121147019768820830818853705648319925470383414172742656399487909365405998527770221939715025933069088379749027621201738103134224883967964826288876430681484554265445871549360823671113966164636039886884646484909568789659795434536444705035088443369322894435014084070775258979589021445876920209645373)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463808174192793200189671870530131524194678669,295012731564574960190142353,33832327020622881016240913838126994,19960000754931576289883107172824982,2416735833167969238120587769752,422944692695727235353151967415569006188179635590574728070653425565,422939870998868046280718206101191946553302228234385567135190628256,14318407026049481629844376046253218470037206946,304682955638128525574453155,379621450331966111025313703,37488323869908682717098,2773053395667128232392851175343,11463960644619521123388892121532762926915794865,769323143683992468651410005524151055858772753265178546,276871021986040802896426933,11463808174192793200200552202906663186767034294,150208131986118472805017372058199734439023720252711870267351521771241336761191709540595671,27449926251737575045086,3464723423222727035131643589162129230927030085055188030151071346440191]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1147143958475140329214488403202937265738505091039176156979813028395213568043266708831472548069419547625430166995187177727740877991605432094608224019448711966702835807721910727150861728117617924044006486377172486932877164535748131736281558639380511688011099833857427011328338392546434280500393481067198428107509078991274980659898968858728454541353603920548812267152627455140457661055449153173779725482829779809568383533304381790315271135887594843882967668213652522724345865368279752529126300070866408159062638925680131075467118002231424295913169460953458743498275825669626026919124056588349933440660315182155185098735560307841833486454212883501087110465140317663559803992378200778796734396093221995621245639627000135063912661989836261981568209895911058271939456507766329995126522863222761300975901996193499674453106393372024332389791759419033106392790200982528527068775170763464206940576224774235709988511483725502193914753989500863118087976027211537276548676971958328886289743410400793109477906485199078822203302906107784293803102193190262321459748682701118785581042406709224942489183617868632529351647449892094754331142708128412969895717920088327715159928070421777162108053566524432994201200083831113547338409843578795742800933668307322825387709459859777488460687477701484056542705397268037667934692681644014704483097496606600795408049996668712001239442285376830006560231726975162389457998905342559636032221301118546651085365587250177166286210508302799995374512465161148854472080749376937937420106739261097025172316029602461257218281767010249732107188970850223450693094857385454181397938627802079665499160605147365056739347857716479861292608409293497114624561799864995572167758567433016978462925558754241938696079076760770905775100298648013206188295775384583941418264780646772500827446984289227631195208673567796153365019295784906355384782981837876004445887923829040539835825222537951979202984654226061220924913009493874348941861380667315322597211942507038050360903865647354153062897574042200776643995522737368847920210835605957975488153208880427351269869737832966369621994338363008568449953902017991013996973070370720968811554734130299975296772924257083631649224040290236129102713262758753807616645378061380936514403736710534113434460773499886440874579180393371417069026178122214228066472232914337476627640992368227824953500568746803134034954026534681285051979781046481447548426210588704580086195493830558271422612784015012116430984752465500275676761803596193369056647151659712751074308963199174273675981876393859529918399185351742511471485737730059324104403704961442216656705208713301728815820250481606625787115177400505379634718314461000798588861282178324506423126765570823672260226570805284297277618855272621311264322828337366633963394490547109048006563107936123005178274017126229239630032004501512191025839125507835247317889323013643368)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51628402221541509600429460421780762677991742582965671162034183,11463808174192793200186043617331761739906431140,3050435389646270299072333756654,11463808174192793200186043321391071292456941893,769323143683992468651410005524151055858772762661632329,11463960644619521123388892121532762926915795274,20608195903425058517593001971988823,93911516562987361895924066890017490727793553848796,93911516584767427464385384966125326660951304583646,93911516584767427464385399475006842175878725908959,93911516562987361896042923647392769231980936313312,51628672048511390929432320815571121166120204947137897056975329,51628868240879947449658382904377545959902787218693448908683746,93911516562987361896003309564954829269684639250915,93911516562987361895924076567622946361894568737252,769324606791299789397123158395295262522788111694707173,93911695164953587572891010546300691181927295891942,93911516562987361896003316820280850561317918226919,93912051976876764062861275117793053555711391578600,11463808174192793200200552202906663186767034857,11463960644619521123388892121532762926915795434,11463808176851492610398606563247720530271549931,93911516562987361896003311984577572102801219402220,93911516562987361895943888444249938809989006375405,93911516584767427464385394639303563717362027084270,93911516650101641913205569951093755765775857367535,93911516562987361895924066892969330142324062435824,769323143683992468651896872500831143539256817366612465,769326799043755785751500523350921548883035206144244210,93911516562987361895924066893559770067870843943411,769323144397632650552980029039360638033601074084198900,11463960644619521123388892121532762926915795445,93911516562987361895924076566737070300792282692086,769326799043755785751500483734421554667921612964379127,769323143683992468652059111956105237803808994842130936,3464723423222727035131643544321067417697111687662083097276225765390841,93911516562987361895924066890460212552577234254330,51628696568451371555164178443752344492626442276617223444642299,81960142552401563318943259059758462573915560791676299259427324,78746266463883582767859334875076137368871154804110713588824573,79750602741545451690073061182789363995447531675224959110887934,78143664697286461414531099090448201392925328681442166275586559]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2586702541168721095787400164134831630220882615136027984888316550182221982844117470526032746906249160777472712754886705452935634243386400054771343749036784811668449723678798445512523559396109545163703221124220848782559009085473647242817006243719150296226593086921833473723534568787066236702420134789880436749110754117741846211076896932435911943619037144804515432095932218366612355418167485470665684963300455750856424752642352848339509070580003085404837119358760810775796356125372158590048329024046853811381859052922219030000329678660707261231681073225998238069932041387356271865756758482679838399018712164574587329142563330918870347893174692388156226372047323855741357305300391005355352374559758259351239388539025326362471161688209859024223565285629298157224029834632147767630212446379154036432382719333950316315063389983578180498032252452480520762277127392391416885156556077037512237977090802490221691677674449970760440743756177405689810740007077796130572623866861248466965180046594531229200888870803171506815300669197943480989680007182707725163177891096143086377047001282680155344680314570356529703189160910180459172110048590683663884047691973508814507355520439759235183733595027469531814134674809062974265882599467663902800690583854737665657368798568584433581025019231565908491281250055944171236498513690775427071877735424666021823265327810671932986832085987530249457718284661760947072759421915660424174594534979279974678182830908771527833273722017804018082198043572119257278955621813063851673145462497769800423399206701483760526863634434654140981812119715940225252296582313948937812712947129542617502465886991912475131469252724633700639610475683622820479551015850012484601645237698410867378223470614431793975961844288380332597851678378637497178951228271885092069348767025931791973292705092380809189957682100803379133029303429537779816172329095271317275407708380288289964213421423144426114006892742677617020922814444456638293235449209045861210791700131678538345041739314492970920446326286181462254022011634810035314201032309256869909208784000243463131764570431542656228527262376224053010613546565714247306812652592898025370407649125197082134879809770895817755024511309271424563022465327986100247594854268778226861350780681884469510858486871092605179098376447986087437207086471472729182742313587116673133872772964944000520056480244294058970467710947568424568507893984845833398458367461201242005253311731359192915930483917241326741383970814332570232456140013096742290286021507172574362015455863869682601428828749665250729769019326336861638604459556362314354246353470844695285474890563731090334009084774594236036353087271910340469110005880771284901930583213416656052992337118292184389933100335016924241206004269511129057179436739411511150570937850794920588262511352219161357971313000746790680714248425369538390213681321339868498761765534055309711988692853844899386442349440258097274974226210841175956003584780003940596217385483991737814748445)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9931340427954643794630740145889956851543609367283672168961,10029420142570060681565674355627576639295208671103422708226,9735180998723810020760871726414717276040410759644171090435,769323143683992468651409956001713633771294636020873732,51628672048523083076351777436497467527501658786869730902030853,6302331125540261369468402812706412384088392238220524665351,6302295204386037813320898341154271350823292134883673258504,82161009807933937103386004321301107898017039793289139921173002,769323143683992468651410035234707128190868998801603084,769324606791299789397123217821253737375560925837539853,51628672048511390929432320815571121166120205037209889604385294,422939870998868046281030481892115498250696134883445447134639569423,11463808174192793200200552202906663186767034897,11463960644619521123388892121532762926915795474,6302385004529050835943147190779860335190788456583636728339,769328991296211782105877769440120234089628556563069460,422939870998868046280718206093880624134226192158134379988748745237,6302325139229554834867460496738260501123535541895840414231,51628672060497167061455970122832264430153892898528176886790680,11463808174192793200200552202906663186767034905,51628402221541509555751734142319352702219705481036111477357082,45169180348124061622369467363782461677844015858818365755300410887967947291,79750602741545451690073061182789363936203967723468652869761564,6302307178834327874741233643840054236727492633604381751837,11463808174192793200200552202906663186767034910,11463808174192793200200552202906663186767034911,51628573968796775512550835051448924644474173464930141227727392,11463808174192793200200552202906663186767034913,769323143683992468651410035234711998365491638746495522,6302295193424775533339126941523318718523144230362657602083,9735180998723810020760871726414717278254218228869059721765,6302382007718159216970644942237693866195982317329216453158,769323143683992468651410035234711998365504832886028839,6302307178834327874741233887228969480547537720971397184040,51628672060497167373797073325244150038033614059433691903703593,3464723423222727035131643544321055451237328430292260959329668776999468,51628721088369064147105930405986307297543407234377713588648493,51628402221541509555751734142319352702220148256943673104808512,11463808174192793200186043321391148259345709761,3119760032732722245079463246531,422939870998868046280718206093880300011847196373252447007016106692,422939870998868046280718206093880624570019771760389844281025772229,3464723423222727035131643544321070076477601987186665590971103791626950,422939870998868046280718206093880624570019772055609840047014099655,10004900213916206459831940803193171700917426841251017407176,9612581355454538912092203964242692549911029625972015250121,9735180998723810020760871726414717284600528755746703424202,9539021569492976246891003306939477709097330148107202345675,10004900213916206459831940803193171701507794717999854009036,9710661070069955799027138173980312338252996806540602391245,9833260713339226907695805936152337072942495936315290565326,9931340427954643794630740145889956860694095240135041104591,9539021569492976246891003306939477709687698024856038947536,9637101284108393133825937516677097497439297328675789486801,1904751845430627781097657865931330880548728005124745672058724524230563299162929875,35450833960539558339300037752199205474262966140988247208904453244031318741,5621571819971907265234353363849696846829573912662524415867305157999319,194973537611273941188006117855041696468746745065349000240938908894449554488687981058996953,422939870998868046280718206101857209717126356881507332269395950298,422939870998868046280718206101856560204589611419696713536453753564,10004900213916206459831940803193186209650990066035691109085,422939870998868046280718206093880624570019771760389857476507482846,3464723423222727035131643544364630872715151797097223931197417675471584,422939870998868046280718206093880624688878946692015579357884201697,422939870998868046280718206101857209717097335872768136939186207459,28383014283040579871798423915747331883585207703708318306250555696189029093,3464723423222727035131643544402750474070459921141418705732676474419943,422939870998868046280718206101856560640381980472656959524844944104,232513653006668430309772688712320485690850050159844289055250010033505093958378,422939870998868046280718206101857209717116678685881971005981506284,232513653006668430309772688715243979663583961995451504976179044774244107500270,422939870998868046280718206093880624688887409763228855897116916463,28383014283040579871798423915747331883585207673994130143058580260063787761,422939870998868046280718206101857209717073157356375850953836083955,2327190338966112931662392287423308901700636297465300797223011417421185537283013364,169105504106445226035612716383156868677470249552660999297017259475319829830552990616009462,2525685431496448285460685863672,287758586387105632583105273,37488324008449295301371,3464723423222727035131643544321067418508517027462472036889450884381436,3464723423222727035131643544321070076964548216211178327188478953929469,769323144709843083332408753020857594293206822023346947,51628426849224852387214984809680421093640618011124665706363652,245252951054120384636087392799660194566,301049538270257990450395911,3464723423222727035131643544321070075341618672611277357017710299593481,4576211425201863436,2139382857244862179753859857165,28383014283040579871798423915078206074481912011666456508802276583022017294,6302322144612387602744178685502430384558019855845707496207,769324972166845244374704001408395320737972026038696720,769324972166845244374704001408395320737941239713118993,769324972166845244374704001408395320846080407328144146,769324972166845244374704001408395320737950035806141203,769324972166845244374704001408395320737980822131718933,769324972166845244374704001408395320737897244484057878,6302310171990796241917575179537574467485556909301427878679,6302331125540261369468402812706412384088590517550408022812,28337549971198377376541,33797732176031713475358,308310325320554326405626655,276876482906941517497285408,301058836402119036642310945,51628990807583891034314862010127580835782894052262720881179426,4120018002179320646104241584931,10142403264407387126731452153740068,34156647478486546852598143961938725,422939870998868046281030509120686621335295958663727870867208157990,359171079613483211383614490536104213363439744653659682471217880457363677952808,85080896313541645765783302704748051241,85080734004695224972493117330371525418,85080409565416877609771543265702492971,301058836456188620181388076,6302295194155526352004577913728427950094529905212045671214,20689939689471629082809021757209392,2773053392567967126222205532981,30505942512520507894598563736075062,83085918386032233683047832667863661367,301058541290275639657806663,51628990807583891034320308521840250107450232063718180009556821,6302295193059266303192350765253845449595066423345461607291,6302367045962306723140814033451549870358236502953328655300,165506330457177641579229992759609932746,51628672048511390929432320815571121166120204460597403621702628,46773628239752292383868226116718351374027879922663,51628402221541509555751737468959501923082784284161209439140855,422939870998868046280718233345716239753908683049612065135905750015]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 145395552217794458347834842472075300627164543370325868585931680705114556773113980248277353960683958355633424872239439678460151077916350585185955031652851032686512257803100641346535856061354497112505465757096521306623433817939934291850626155636649259507815818801108690265348594886316187816540123997522628334788505077579457684753990721404888301794176559732038306893083991866662716077142406270808660611048258520890495569310983710812419179427212021839124420579671859144874996212452960604181367960730414177116074746525273804624714385123950155029986142343192892192938634090587087562610527016775187147641499091640848276008441531992315296920707969019498131558358247176190727502104526710727305725093600685729710690363532725938563549377068216263736043577033759988533444996986031507988342447689256636426921731228816336644938788409070097144945285461114065854578184141857537551123239864105429044713532279757311982300068957839343855415825712430484174447329498199985548953331194494527519438031904566179319508268554986821638662077351925515882160789969119939616892596638576101534247300097597236359939231843887890025175766048934489592099149149095476785022435270715222620021606421131417161145838054766040559883090802867407862236597016450774227429235526940686149488805497136848496791786950541948494892950963201439970658291255115347295279578304571212357431692337815010924343105480325410909310291204207134186055834097406064446872978886924284065242811174743050476086462714626610384581706123537472691458153774286302159926016773294762885440725502026628599820233534428296124912804217958761528665704218288690560718193372835755168723964173946162954601872021142305901241817809838227178108595844786573491251057837053021895249964892836132187224529644912468064743539134122714550230836094528370753020175079345544153399973289837507998269468601754285784780331602292534940306498948325620360763170725929493940080641558210312464798592247015438678888642119346468491414821738089150636934690192348566382595027026669499501155075433638252557689774504495967266286923489831745709204779026419545130284205133436148636646697055093507124464524270968130238573193696692261373986716570513065739349546130772763738951006911949768551862996905032266058583822603009602299998565400171062299203813998961645488144688936925228919621496782159186120294368278983565839769654351057008673218085660742142533156450505653430672432235982763707291097536511498450495052918797894379808692231877661899142260893477469378635290296436208121470988532863683963438580692393258097805288207510000677806458348866881653299525034767756997914220367975575613208588062732146866446047732676723597673645674784830881875869372293790654225054498352341189963592474068018032466954775258251452063761956961860848006817191324624385097929985438720875183558710420802494400327114590539438507383355772370800684781405272449780646811936397775675054771245600217804609347956996393902631031210197831932028542168976700043057560731842495001754609126465847765060369193336032838519085749560518249961024947001067237291711508157219487489130430132010277008722383562158125775877849113084146486181373734313481799769298830008086225926686865734994673958210844087103989455329354128743616697168703821921461725462915979871759650509069212364061946980206531642238428820323095199580359465805433043572617332957354059242463511620912036221641848800410578691575423894800507113230231907048205244618572236347652821820636988188979290779127883906294007976640333721594154676028954)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51628524928943487112043213740026902623101768325860720572251139,769323143683992468651410005524151055858772753266260999,3464723423222727035131643544321070076883250179259698999450048817347592,2525699947904559676832570358793,6302295193059266303192350359169800549558221764474912914552,308312833212951669333343353,51628696568440044783654054549042307028739969777547703024368814,422939870998868046281030481890118086107173378512095592713358163192,3801447146244128005,308310177710478381710359844,308307815698557021654203686,696981371100481597020858298937996603211066,127827554178830098011023545094301571015541477947199643664371417067361500433960296208678338,3464723423222727035134201707643847360497538294210413596854150889455103]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 132016521768585189681680465810181888656188647566541325314915027513924216022867887797917139014352253475629751748087655024806198932046092915594695954128633014558116950646602956016520773460302963698519191665807719175459429015193887469483759025414316273335214975223972257353843874496792981465487407502486821464822402430150636621647650112346520016694242991008938322982190221215852890906474019925321101312381333123687046126388561531340723190287512233533585894312103016986241575309713545380882776421550508608284709150121975716655247776970044800242088873384057236100445403043114793807856886024043163879702866784191777796653869766466417649742216423910229241940517390621425964127081668673568050668333477557045816432793837796837566367042789475817822024994093338642065617248214040615354727629017473864748979743616175935808123350239880687398929235174032492629724620655318529264193242059695918374627301156996527940012713095950962273216214558021399646090779224514333330340999543771106836464397258586221209678390143376252079078553774719179833443756127712320314404174450014002315999788629715746897877639249046909461744957273983209873312786260722854744212612972429066218496594446516512412659191570059528660245930403028848758061200351041796544808805447827733671302530386617507177531195344774885436447346351322484504054015234632754488116379311864434853093198251837104636269958721636516880564349473633215904999278745390272493644615631486547007162946695792412115482152093611385709656077031639904349945568967905201518263075300662211376256984930580263645430697429799034190028339938461418770698665926158800017117476580208127424006915807115313801994268736034871034491201451782615794232331406270809523697197712455087439767593153375740288212967433693170919874746198739275300995336363259339810428471480414679825341317402790805918447213102516954288202730042429056119977367144237641273870706729912676443116632216730142760641554519021457781211264792257531466173610638438579313990272178529533317105061972123343412311493497950060770612905077402700264460261391312198611548991948713105839843003222284374010560677935806104360028590984088555367753192486139741066417345538871288793916646307420258944905114871574475154921391132671075622942083328738324098643315137380970744154247559101148115842289774314921587080992888639780324013960249692876772076500051816840089818619224929486259336123469234320840900973530300377787224338874753368230153423521265478994837503247639429553162399047997197942790301885414109919890574497757166975552595313940783251844013794767088854996307272546629343032728981830170452977187294253198179019055023898501103553939998990343684723485678180464724288660165948138165792733696959641708465473463281541404118011104358299220550503012031868369676852556419550978004836128563187950001970053148681624076535243425337927796773648103038157385196)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769323143683992468651409955953344793647243866391461406,769331914478088410137391143760692552772265660124511780,3783299521305122719464814525990,3464771155510482752809621754262168070140693754560635620305360402005579,6302295201828409947991818234347344122066262872357466291788,307104351286022946472640077,769324972166845244374704001408395320737897240725831248,769331915280915244595490972308491881009676503873764946,168832401916348377973634678692070440532,93912497991788045672719565599774142090904799034966,2297839182273552999923379879511,769333741176533107540361931415823757581791537298423384,3050435381382128947448821464667,769326433668504356007561136724721438803406650384596572,6302310171990751700324185693771920734399259781242868219489,6302310171990930122627967532934701219561296870751612452450,6302322144612521565124333185446044778753949954676217888355,2436553755900015493228981960292,842229881228041817702269787258064901382068714796320864564592933088768619370183354168711336590541121011308,19064343256810397136178317618571734552302630461368536821384034607471357653211624390255,51628623020639859576150630381172190444391852473011990510714480,6302367043769875817643344038646721192132306931007750422129,3109815400085126236027799715442,3644650234838872595242509942548,6302334118695614601386818808308347894177061561098602561301,6302367043769875817642679424648828734195855027477610250007,6302367043770054267160410635514084343253985965635989159704,6302367041941392948524762536425772639443459164338479972121,10480733543388004476500215372296473872913023925756545094480777436883620863172986867078130725437214,232516966424626153761566763806190876691402956268279645066618277170400606830383,769323143683992468651409956000499984197936718291943383,297428516934256602317963225,22828264235497747211084775063042323388202375815688120078636878169324061867478646800347,769324972166769013813516315732810727805953134925463516,422939871072436812805091395601768622640322706625243635658200989665,3464723423222727038129915090279762254163461381544528114644390727925733,3464757986050338588517608273375175334303101616894930554408725973843942,680641837828534723941344348956077952319467,769334107533371240949868277835740955434205987772579820,28383337896203586468623548757978564629890812118546785584816380176288202736,406213244093423620266147825,3464723423222727035131643544321067418508517027462029387089275892809716,769324241415890456671393607464410216298553788794683381,308310325320554326405726198,2416716484893934514337261469687,442485446296811936375324664,3464762926782958611970787764393737359028172768102057211754016262078458,6302367043769875817626728445280767012225681035311050932219,304672625551501635699556348,6302295201097659129326366856444475644913394380014502559743]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 811578158244695692446871737655001041236152089255876243902376380090276013865558576928903844485926572688071493605350968669492277596446940260219239502484997822796786153151273598907705741745813424280831151166775576648049250193014573836167917244533569574263989470553186785826716200998291216807255080089009810245332015028534130849478634048444888430926325212250624095004186951485560412437614009714325233524022076232851398032509628903230467265335416432794566481907746038340086359956754947011894674308814241870637959360721547637356856240537205642433532992493378205927570564324079432025944832198880301437126457492918003138367775105496689408794432765344816339257526957016625232212648071994779164557299708613016597783735038668301955048781142472382231452323943159398773138945380421972150850444450438017890900957966427992198548739807253411375453590482914589971420214897349517344892573756445874683973768516337900910288932784592706303775067990591608968246158145603611989492719930024952318528266882456129513191903984419695063142715891927427125607530537526836258776145866701360648281074971325025441103569601118745636971448207472044131909949783919419897728050979287339567324046157649067887697422242853971405367756108690805310789376002664033148075673157127350046520103501899762960026097674362357484181875849590772309878987288806846702945556938098636063718466915504846847147055528013973358378585684729597412661524010759449543850509155654171153920410720199674960885175833593851382650486929395488991133119396815050707668341143451213395023238332051295810708552021706790251399759078565573706730809250118546336840780510970029801076213050311757915206171849958704047383492112148884183564470848896535567803216924802715663769959949322303747534359893499775351612512137996960467328911520454041249612103533436175143869559247275045994315309123018774290086313492871221462646936390619259410398016020340191349453010956079719128091157628060776440745667306321549275814365677708457311816771039766247886804758796531780901678489357157061038293446011137630480444386040954633724205723232033685468620499054178170112699778909569690348081993863570014357454008910204143067925475869901877147274883395527877892225334776161259711527916421155582903393169687310459052558644623068759772700885296661405578647174853436297170588031681015537754571257300340150720884745496467031826912045292611084680181218038831818691877772387773890796284923303950359494512695624580623150563311646576821636824170855452840136464169415378881553239039613586215108613761115188994712794366491950190901745740748742566877301056602604832713464914006031057897352004053917215197037963092504231347324580084274361931740485108918178424791475694343759896617031107791619892546926319300024489677460162627971760026099358039353441571327348238146268139442381355738343616894396337270178528724218397047600685164498654984327085406725189176398645495250011763429667257520568712568294956542690602326676292561602441503050426452532542302528107110729277)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769331914656494388341229494839902879702171803668725761,304677643984659205938888707,6302364048786039694835586055358469448510128698839071473672,32470161148235592417291,93911918172426840770473627287764543207638587162637,297423793991242603572084757,769331914522689919143887749668062379421992225053360158,422942081593164555536221489424343596148583600707790895167491555362,85080734004695224972547160525899841574,3050424504739119251528302051369,422944692695733222760073911222063529476485244471964790168589975600,93911516562987361896023116605583161166902401974322,769323143683992468651410005524152089182685655662346292,37635519740046482915381,14318407021396939443587215975084964574723227702,301058541308287835116978231,422940876217955929697354094980682161028676145802819988011410014266,102811264798344948449984104889900500656991010975111145277619504470224268534337323777643111889234608197,769323143817813275391183827359432995457856910719205446,2693815559385141724338364530760,28383068262177501799711269925256509857967641035829255386372039349760180300,2228553225847373309856448692343,422944090094044447677905178904866843413302312094307648408634278061,51629113407228256565472335593716273834851678028513717542207766,422943688482168957218877790899762954934942370874895821782155280664,25318220297940436491960369529422080759904998437783862561342880653732907745723171127583,2466273990020326973548693045536,2297896008576269410524477964578,217629966953473944232968484,25680714168521618997547,3763492480381408793662777606445,769323143683992468651409956000501608376106333187621167,769323143683992468651409956000499983819625550815445296,2109704938332592719011907387697,51628402221541509555811631817835641676589351321648417099759922,51628402221541509600429459757166735074971682744358021560025395,244588336937365125875562251695423996212,3464723423222727035131643544321070077451365666825590181392686236287285,6302295202559160766657269693449186538719300085785652642102,6302295193059266303192350765253853914880051221670518866231,249915310332793356762895686434809463099,547811743256012558756308656047095474562172607635669310,6302295193059266308646174286763518674132161675701173633344,3464754697251131630729828068069998793164716175312040518730981636849987,5709671412662073766546101329695450004703854918,422939871268599236287538488303270645955700618713164846828386271561,51628868219926397895344176860622696249862819459807545446908237,3464757986049750077303745116924136751164633407558140551023740136145232,28383014283040579871798426840088825489854656759604878248827066300557640023,51628524928949333073974712071717001941155491147843159347970406,769323144754444573729469999309978530525594268246229351,3464762922563985999280910228931560960347552846422703746251022052311443,3464723428043614736679157784566805210887372961044243862610603743855036,3464754695041199393250699454085648173595027932743375578351705309266428,15603949489242384241801278106685370128528557154805503735093627881815043889721462702591]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3846275355474927209621536622316593219801323018351241037046294106614206061168134415793003485798212286182640747231022611116864798605267644435632992874101890188469245271469978577973879097347163079783611509985476928469147682943094908298910810273749783526508636041854323822073878690012647512646976858072386862524337743429680000043022532116018605640663870643965789305360165483786991314255851650665046794146888212111200784353092176455293482899712097082199421361264747256359011041233461801753420656753711406416488930934762350651788710372995801570519390082744840231931048355785099451510005247509434896577158166168790189466225533244365228687359464268734273862058649916667195255954131639874004261516547811724121215929068870199476544350262466280608883073057341271251098151504678769876232460183208862508993519295963129756366933664367389384521792738280583447579582578769205287760898788239338131110616279446475432436506677136704540622714311378327811112920718506444534274334826278245731444127453831806364577875488960127621879681592276464929706389204498349850642940628783743458232407806898246864105521509985447076654624766233292749656449874805987081085051030600060220871411233943342396487042523871501873394240790192113432072592214160809788902934440393793620869800112034674117076173557932934167852419467910256599158166240853858473520148842743003263767926329163480713732137528271593977400010555298673116216723485851023379608873818798353692346548418654051270733398158903722265116173539556799501334007042580988168345910547095696387655584183704540606009950714167636581767383210774230435157670929179674051569641037412160206488660907784029260630740144688771179557086530099674700707681284031949769554172994782420046512514392744731768016484894020991004202243444935837433711837060253396203257505802512163347120085304573458787368121291873802144874459404776572008482611795537532431888227138227293207219839014846722706099451403517827372070959142554005554772314897705993317810876490449440942584232396519666381748871124638769788363699555493349254817483948663579405285104799683384640968758680512779909714316540159994095979745539437294782653681948798596438141725698688050179535990057416004324378431220320269071977422938608000736999477514802768065098247261121592952933815889786119821004535290518670007030312380465481388754393205586729762556406265305417888224632403142684465059880615423246815025925968557875877228271981783784268907833798136638353644488558634547871981102953575175251738335905662562649543684704395842402535482067477957991671523728454874731057042608721229541463914765461672887841431209300895698539862158519095344061216815391713073232334006038708054624168541899342535253416640069677916721073772863828242103061391545732020224949527947901598604929140728130570516056832897964711208557813289911630197260462150748537594439491452868985199191776085090370227487619020077140536517307280023968895884416937092434931153591413060984677952300152890522521312966551794114409611807092037966716783566512080194860437248032309160547523697759718227583626554238065004618354446343339875391149372422424738350376963780230259183647042)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6302385000873512470659821991390749883266844107990323446297,6302367041941392948525428286416886825764322349944411538016,6302295193059266303192350440735266400921357914056088830681,1257898213499882221279117066970,769323143683992468651409965910066699331174267930755804,2287990063768978781201242538717,276871021986051799087104734,422939870998868046646718101658950127949922754589509529430603875039,51628402221541509555751734142318877333244619895010550213657313,769328260947029781381102883805007634565485265889411811,310731423965091309408535268,14318407021396939443589633826994409810714870506,26043812393671330495384355800761173,769331914299486443911714176809780942901955367273776021,769333741176533107540361931415821838255729937189454788,51628402221541509555811631817835364342959931974429485535871980,51628402221541509600429455769077050010550639962997203724944367,1904770846546159513968042758309284660826385271367293587531509804508631807959516149,82578261099773874511943329843189860547087743617333452578997033469130060164050967355980808605844161535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5206536838980502771867102439618239573705127420832632727494769135100345027563858555713924389515337870407090656889895073532494451168165048277100831153715245735126310014391889951649540019008436354491021239914273147505976592552871682075281541128304225332975003182998748218552144599256099442832003810429291819030487902491554419538889573343818318485296825882771212855400964500118477060628905435995363657137556357500565039734840907538420844698709525178316879281114872266818656914108388181393775852969976439364663099544759418602275609018604662259987597650633284959190905539229218219159898938335217649572855970070141702374429992043308252180662264085279536416696085487656035584580586948947466652287954852571281560104183495565300799596113765004351405737739080467102287830179606753074465934753141033424195627627221479509507595126781068737655914303912480903428782424325712781013711479032804004202125700722137266974685459496766505751131974166466492072087815400933443712263967465089671050177578293110504377756464186321011020646253047901613791992895639985980126657445586126665993188810327628335042264951655305992444798491215775799032640258970100355652891489185285365588295647458790281573389126122858700247991527226661906362262937465991198817182346889906585857354920559537692106249615919471833921869322939755623383898970351268858210916180454276722072700503673873922912920319602133688803232966048902743870974617061676999439987347314108840126793671874906199794961629465942537319418569540727699784551730868494164958802843558558020966860384699630469534284838288660007149121498588597741478665340227188523564126555864340757620211814672511492892793626783563520281438018078934013618574029785996908833003218761922166075461333774119586401219474099415117313754481899297479751088213496415101540768095597882358120149826771171183216449543218925379428169954956714372284369011259819181644235123668072902792868746502972433631533392234105970923316990954962872353811115489715821781362233684667262873296557276183675787554092449595180958899507833866273114340859310638804265372130611617126178277632053873431079183216467984307746558498877427405384513338328689388211615280191030832088826514605299542207385964427743893259995131744963304895145156211468015883158231710408433004282960545481528854539618531131110704378786537765216893736405069054763946955463939361198843896075296937385925359241238142365095379046429097309114079675792162429464863981104352971238997505954371598362070229318090193122081880104426862761248788240049260279131733979708633362104273264090473690040291738332328180247179085695442961260556827197877905671039649433408343513460752899612336763597765770423555938934277949710905493177704946119221342132205308852210556556804522922045928358521880733350427712784093837205537885497400208282622232701461149727961216876659194605478304042838484043135949295943281986242487756433272226504)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93911516562987361895924066888836034369768199046327,769323143683992468651409955967858987068341730575074488,1450525790250113884196472902925408590342608908626948385365654146818603871891209715034268189885,422939870998868046280718206103851376308590387187756781740519343413,3464723423222727038129915090274318401150182504518732805025040098936126,6302295193059266303192350927523039100406358206324397065579,422945295297493832474460617925074903059272331824048634598331270591,769333010425714442088902829573407104292358936719214016,6302307178834327874741232913504934151338754579888080176577,341072271210084416186630784144482793412945463443328836494698624338757371807181,22828264259926616480921770726777217167656877775479733347866622705343997986462374020607]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 28257047121798226274061447740220025547564240821811328774755209255436717646561421697270571987369655168227762997580586370550417406038375268461773395740861619617689805578712766760230262321603649639167453927307037193564113125356486893959411180677138103130400737819236385121503378032054980072957622269474546465406370196935062279313929457200829056146796102167970380581671129445309634892454099053963290791914317091247179366442459034297006189643291330240989748735999906920210814915456831852531355201028622002116079162584814327587348322516184444164967638099247618236067562617832373621727366511782538106461095329401653748960925227438762829124963514996649738528013035855822395865779170890175589791967566263624926575509555224758818202631452479327838136124097604171547339482822723491816985901026079271329310153440080673075361636590977884944308690670365223152014611241811500739496056487039491177398183497103882250913930990766431459513127262459494464789242178638586570092281438522708618585113353360531368804668270345551468037293841150485634179285554286427993950512758758189740268568518082370699454580001946321004219184173975991860667610486512296831972526793896866221828231499665597824701255230905703271159893036407965844459826884831912856551265462656940458269164042953585129995148662678740566632398956513821096322076707828804984490390931110622394989205663888190539693777671931770100573905910265607782366477968826335886218651490439076035770610580820313602068422677871517922660240221251028801700470216047528561066949874525217679040366153438508968151055299682392844756170976288216303796579055987895506470761635202273168439160697852867799982178636976288810594099561788790029811830470692959197481636747255507748878630656127626381867028775448620652591957730036960597481222688077757632051469966609742397930172645312975566202169684885848941153944207928941464108369263793185733083922222319450040621954741719527881219364906069642230445417587425915185902404770058523887215688438039760135469848197009555289982508177548902094219624451980773004398614169977302586218589526983587305190679821859333445694268234724742429410517985350192324062316874294235203449582352301427362536292116457868522658755605106158792161900452569253989784327899856021666030715459728419609149784699267828456038323075896313653613324614585605864212899141955805970742214011517103751574356956937907553043183249945139382986356189668346685619004186744226663287376693750292572227415931394616157981990306840243433505090335622048847314378727999282301202334627763854410208404943329087060566611475844806025664019635235320059895406512658746638244428531096270693558873537160211163367348580569566677198115554706026245299466104059368288822083509399799594440258918804287160004933327279617494575793810632704452145248800786012892264677603091998456386835579593)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3464767859077069475630781382042213606105027096589715822470311137527299,2786653349059783595103121955937783616723922829063491220536727554049830829333693956,422945898071019670636832311356827043870106664747752534104939447932,51628402221541509555751734143293116420541156903861070257735362,6302367044500805085825862094615926759612127475463955433186,422943688531214802299017381083953375806832292177766976424768718603,51628402221541509555751734143293037182707236082606443316135699,6302295193059266303192350359288700822064197772227747530517,769323143683992468651409955967858987068341730575075094,453165161857556966755236605424195564702576900049533190015705728921683070246224242708680503667127172725275609096800030,3624840776063483376188650932004,2942298726919950805540160520428872782612497085580261711419994005209134613951825704,268762718567836299661637102737296308920742651081431660873761608096719749713690546822770125856325037389586873773940518641268770612,279810931466726422837532047846871844664,2773092081736095763897082103610,12133042793893494673844923472886201235487737659,10515207715804392864237022198585372671308474387292440212753889032603883101797253079997703923988041798149607065627348747787357355671732703874079344596,104509499186373449122052836442497898166555112785878,1524523496409674200025268583169191607519192,4169529558383587914401835108314,479959195063670864927377371,86140281834623880707128929518178006875455235630421170116372502962915428765856392919544878871452011688422489233089080934704772277356180003458578286856191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 24237447233546250717552429555011275261119995247509204305381841264263769488515333145160067392521132277302834094099434650766847383971337843409179630265698431554686642561654925897155959228610081088122097019442897666961246532332584974812412325524760055299493430356861974007476263487092657491349712724931761621011565355148461751946124407797379410922953811670190136724027063745142069434243505276214655925411328860981341215294676103697600086512975533851278297256850283510458935460978405868633951969232206977432272741582800801976818571466833344725324401647870168853464835953250536770221527500205143689200850599445664340374794936876221566948453350509770167440611159961761871707552149092341757034148320729709687183740832015351796492348784828464262094394651125586143720981421302495310118559370333532365189527171144876465141159235171280740697279144117527814386076763021586149118104650759652184983357794383289882614876502835314182937647604258574520950468970054679177645471796677631359472602114913738501266176174958586870808413709962956220872777888215085501777903860176011381638415266028576407751446990179581131004206662503011537500959272439153593069311447742174132815632762891587502743987953821089013387890177904556393698418921455590165175779369277883323408820105923926725730503759264794337325772162888545050961644498073231890150885161664136447694681787099583260617489118110105036711890792747492841560543125966961514998302428390325296083349431149376259184115098733506363012031015591934907776878685157389730140996059226467851505561534475632224685753428270624285356871072294926003580860757133637663653263849477376585306063421389519023185581721626469835485948049234288426854196541604516333901326240838266625721111374729356871918647773951152476173638793915689050802000844221132996436493810537771800594858822959354737110337495663740883011351679934135398058708708737530886159847276576255159063031297293980998601614300793648459425539762174558338671832607668446853632495673994629189265675165106258637344069067528374325475181132427892588074499010499231395636318789190954416866766348689790889724620018036387405895627960981110931100497399550989868551574347695387067461076891959938637611545038955477709403747714204865589432272220547405286921530632097675473975028273275736420816203693518583920396112204630953040873152961552750915670647727690367754937036158901487325387923520845102930509522259275354000829349675383484095523549964019556429632950161641674855496936685420007534641129346349816961127840863601679443782953564791447846769194457226246081891920005079642962031224035455251634950550032118120213864791350271668303913711737430379523845310930650892690226717141090025767865920016755323246840772658925746422532751963197577647383316895325475854909536000380654417604689163911555058554122052354167028123573439988435065921722026723825182678035765733602602936619030678000657515359180596)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28383014283040579871798423915658128902791085181427987417614005795994520045,19064343256810397136178317618571737543265418983297023503672448108509417217791270996464,51628917247798294980879800939587628473729544605586822788303345,2466248593722326672720104016370,93911516579322909593650369550711332895863524837875,1450525790250128738150751701681208193163564850643489036951940903812483277865829407704237033972,15603727117767702782752013237709450602660510023645559994204943491941425185619292867061,769333010425714442088902829574620900052409025215547894,422944090093993564402409090882485068524508538674144089542063573495,1383071049788908313019821081604357647976952,422945697620590940699768115349046155927639386707406288101034969599]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 23291581098981599534361564465318843759379934734362325636202870793156728275812413225175498945850285246262372556961641470333389334082366030333536292762165699596597656149175367155664022501503786665236442872393172521386705669867788752883901095342313728027636902275544481554718970692753546566023250494809548448100255006583877662100770318724499943179953481096946269244650897164576053501199451062809714186190591414757165492977353849873619241620848584135012596137642412366644261880378764766729806380481961131896549669883521576057417639936278287294729993861258831603089518406835086536701785188635366591073170826476115652128913030948692930274261955608884473108952041126161569400662914243160391488888413914305095600076604270509561493338758404970956807092148121007140847794249947532855101120097450407985865716148970967428552618775482952449361587432923596897864398331955734911325382438833719698680641379060530974319072255715062010883383269215111150285407469498316360772677795425296060032474748061138531608581746587789625944715104082935033858327272526790070806264193693641540757192913901056526467707969248196943273150913379905106348703674386129454325393276439765087356827046941052803670401319030296690863313126752857975023485812749189510239022377123619260686094813255261063122748508477562719746583780691329181704252637446932817424300208491279240862059815735560116860339517233876683949857119593889982816444991533745871800276513719062592352345273122407261310785336129355659716719057094150138604855965346771451230924735810968710303154250625925279368700756479517593106249156297125076597687266077912652473540995641273948474690936408003402315722683847583122129393803705513999313826716879264377832475091896432410476914129420582810736727920438360020900832175633872593921338012373031902407289790681104118466692192239693887089244977275639293737899477708504837051219631916421124081263089228460937331454481506725894903627443168200295437849030044196061030456664805599612659100189729303380184887409832555486831197175376349413280286495059875903617488092590268395180571279168222284437499889469095222395687653381088502127273677742697389779006795918687887182898947017646341669228623432242203053873332016855899484506073799400147545416137980035153873047297897556298033899146553150978767328992204014399446035506992876760092794593266237408865641513544146707691547216059251039406728912570883442737573369324861880217874523008309259425315467292595091534924464005200053493524136844566364283065144875535000300103948997339933123840633959131049156492424779656007608613613951063851329674863316697098877358688131867332861104392296294350550424878270826429210896228296516219044753521267935706514660248503555732966750875310247883250094048349618796721151190996120939003505759605310914971572992243650001261727729399291673965704141438)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [372367600248352166950619649,1047150890084191958051214723741370277808383632673063781250285082214432926632128125599728093719,93912810202213514104048087331033173532931389671962,51628524940925244248466670923929543608351986930693939920128542,769323143683992468651410035240758251371652562292066847,6302358062475377805283178744424388850472879844403033950757,51628500409010813949880180028000357752067151424002406783142544,422940675350691421876773209188766875114722365121334595501958646433,769323144888249044920653738159192840233542031320042203,6302322144611094143187115319227714018247264207602221075328,93911516562987361895924066888836034358773082770361,6302367041941392948524762536425773850141031044109812648894,93911516562987361895924066890460212554776257514433,422940876217875114502816245372917170131587386921873567659655973828,232513653006668430309772688712320485750742406005346170458174068518234798771141,93912765600723117042801804259596628236208377711558,156175099959790773339572777931339673954431408972669553968285209101210644341766274239417289,769330452797849113008796032560584602507639549567716300,769333010425714442088902829573407104292376529979329485,295011698492808666714131406,769323143817813275391183827359427239191017979634797519,6302382007718293048668414543021111874298674615831433071568,93911516562987361895973599004011944114290041310163,51628623008664679241680311791635939435368384721698014964763604,51628402230522071875621502269263668046780820596085943774006229,6302295205482164041319075529807032557951605042534811978710,6302295203289911585322721152501505308877180513050913164247,51628402221541509555811631817835631738003104720057667373026264,51628402293386372731392934937516032271939573597709708154915801,422939870998868046646718150668251757952903137610988277450241493979,3464764571885340042429243370436958288327753919564617697369144253762524,6302295193059266303195674403150736737083694989720685923293,11463808174192793200186043321391071292457700323,51628966287655237180093120964847227662325394202546662035180518,4314014411436798094382075521212830198056987117795041906564360358349806,6302367041941392948524762536475296285643972448480318770168,51628966287655237180093120964847227662325394202546662035180539,290413232128318660688092518515201243649344695448406917956879832638560572558335]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 5100059342221419335583218373437214346577913272276258013820070158237271208007145986644630683206623921598579540982567078335867388031455089470750394281220822514281852617079378145479446646175203330194504658089268694041154836646574777093049003796466134619050247609289053110302088477481796672753422622656634820263814600745300952650938201810360335481607818889605194473658861099331271697205279593801466590170615842272556886342965638709599790034409507134717273695055565022929997790381303992911807989212947493322075173708882859700839045180856529326513052890146656341788207839165116276749155654164032013031006564935144865118587774635584976103941256991500736051776068049429901734762700046501870981243730193627998626690647013525478436665390972797536949305747275625053849414296308777050693374708865298541006387068402853202551641265954714705630300527074924380687603715774188187748364756223553297912208730245950793284345861127967547341958414057238569803904620881780164594220965366123846939781309301886864217155761234666792167801691712926671504294743503910053486633285184576657666363303399077185780743714071833909451978952108691528193655028132633017354249478957296297268485500291612769776012448189664099087490730219358681349073512950662354524283652818584848374008802091253715741272792083323941759575091846319103795474437434157120298802898415853730317178278815718289016770897056906093083569110249128768092079544696634794389804852022331845422901058318874965283249744519805187360069160503764226457620941916917142407400057410327702154222810784631911561143097668262459568248051075212815751254765302240577430291201152123798837217903369978559466471640412968380175357075037172675943503044819495689195617719723769182989246870757616873489243166254818171681567335646464577053028378061632575793867010624751071487088628866854206481480500214364620340612231143057096821391769418007013546350947800855571054137665010525416903820970854233650842289471101719002027915169734069856669188313777277565832878752656213388919145947257471896334855714881024794808279505716724209773918921164510270966790566237412073662681754749490141528690188264726523521052489834805854031956390426711988739565305901204444556502795923106811836983556009149077427016890753845301864515770911873279574361649807068682047829144445600030840326787808705464651140986857855432952471775140961015004437728989265580781686971039315826330096732786385361989480507596174894067455227692773963798365806073228326571952347946110313216604827161187396492116593525581276072161446800391559060740779191581689123307327105126411336247496450439659856007704547020651536196810977996111119951779395836879048075303332898327858772402505438840273359961891040711671825124390981787215332323011650051194483829879172956924979769016681520123228515186296889820216122361719979533126471929675289875590281163896619146569011126065826765920738606693279931294375828413363396929942238332731699523787440581766000129500404161160384008545280848411818711310079596312877026074980025779063904479734914885246716439477137508195353561472)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2228535091959916952034807565483,372367600248345565317450951,6302307178835398441183180344494908147240982272739802107081,51628917247808160116931783868535660794646084088928297811201228,85080734143377150074437397927974030544,93912497991780734675324105830977356455870305946834,769332645050468446893380850371075354406709941335510227,769323143773211784994122640511991292550290795645914324,93912587194761528797816671973850447049316329868503,6302295194155615571320920626403083069785229450057354595544,310731128745005373267168473,34093708813911246163163,34092880057020468808924,33797732151842458160350,6302307178834863108961546319851233363286211800791298362599,6302310171989681128431075144573246585393025942697918352632,769323143683992469317159887691146567723639870716136703,769323143683992468651409955953344498427256903744900368,769323143683992468651409955953348630497922816540527889,769323143683992468651409955953342136973784090868698387,769323143817813275391183827359429306109083951325007127,377257298732727208483224148022531822146011722129873524764461698099665021586714,628634369298922249612753979471051429468172895689443486075324747035,422939870998868046280718206103186762310697928807628217737928789276,82964478830063432241156985367471689179936213620062004380814621,679645010575879636919558024130328077762037461975547933290670968094,63078620532358427581325204474749940656858422327977716075842849,628634369298922249612753979471051429468172894951105381751044984098,232513653006668430309772688716705615148946851523835620794959125982269142224163,516740059401080238746216075057150377828171362302506200487437815076,1531978879936082289895067462176298706502892443091903116774905647871961066001617524517914824090,3464764571885462654058288639764803743020672215559714409863757847350683,769323143683992468652383689945399154759438456317037989,51628868207951949739103561270846299401761714741981402140790183,2179035628556161159317361577384,93911516562987361895924076566737304487972905962921,51628402224535761169119577740228582348828553427318987094773163,3464731657976832938007070682094942110259427190768734650402006143094188,51628402299365010509686500770175040590978669188229753918999983,6302295193424775533339792204558318493313229844189933751731,6302295205482164041319075529807032557951659085730340425140,422939870998868046280718206093880219010923113780994375838645505462,769323143817813275391183827359429601509300660973358523,127825732548753021196304492446329392191204210293816895877083103180223402578529815949888962,51628402254467680210881163122957842523889235088090696259915203,769331548924093446733682352191234639255948284461862341,769323143817813275391183936312664300276477193580989894,769333010425730777636600555876067355611025534432333255,769323143817813275391183876891542414578210804283493832,769324241415906792219091333767071057714720627930451401,769323144709859418880106479323517845413563302453464522,769323143817813275391183827359432995457856910719208907,769323143817813275391183827359431814866236193307643340,3446614884892953167704552263117,11463808174192793200186043321589381409740705230,769323145111272832453657695871160774321233809561112015,6302331125540261369470396898118732489393796953140798705104,6302295194155526352004577913728475103366799345189108370897,11463808174192793200186043321391088885717814738,769323143683992469981773885571514507388906486669004243,769323143817813275391183827359427240001773664701009364,422939870998868046280718206093880624629461452174216104393124892117,93911516579322909593650369550711332882669385305558,6302313166608141689440331589049920139253398030356908887512,28383337861645580039016834619020330624039854499995790728012994274286390746,769324972166769013813516315732810728526586249909390813,51628524940925244248466670923929543608352724962586474887531998,23131806249908017378415940985983489236802709045186183481957617864953379386042362940905,769323143683992468651896852679281928839824618326085099,1904751845761952050602931761599813243254191319295214860863747158163618652627422700,6302295193059266308646174286763521091984107149734184242677,422939871072436812805091373820373826311979991595402970577155411449,1047152382175317995889457672589684691582963367621512078584591581371985341475286855212137205247]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 756472985432157658384623338258794476378693910279262349863149446214290556055971876280898678705483568809805971720257369286827060379346828692146952537593011091394418520396820950565229650128235052201731339824555952522162818274886463291625522056678742890583971890996380936017113780138161205513215423656782972220268455793601148888178871054454432466172398551086548394172921226425539588170021090262254531821861877313837783386331768735563284198132857867324707213888043103642080470445450193202460653318855830706058218959139079919100631665016619189402056441981810800565388081432831435663100173799120642723973771470312803125369401863721483055157437046611072281358099152478302050734290073502798281162338921597207380876504686112316897862056782662619834924611501016035651942445872218872170066215949309447481924606140011059515379367279369399481514113857486394642819820504724877635018234887697996732124829956883540580078606605448253062403157889415233539843461614877871524341579177982014134784149134550729202813866058339285949025314749183230835029969413839035133099843720367465248813398829974443635614077871765620724911538342889366342041817879736954512999645862897058334851907151386613227215854688180655010883958470614720785852739800293770918273202114999444871507432371619485763836453245606392645768685640002386325768099075079465953909413477013947365612552269095700871146841252162887643265819635962255481994514184238084081985709105992326220950765979802505688392380169528719494839984113673403651696191459743819016485171958668683039277551404392089905357376464830843307868972612171585200037244558698906349749364240750222948436154898202498346574698596464025797270458728472160307683779904781545193911582290675507120006405732834779717998748487022790201885183412551339537390948134733459914059825722248336123850730927821377144982800436742567920953167358286344109125596052888908528098187530068426767615071886975232710158201751438244192108330415429675112228506957002592336397688904586109721338562109942307649157528047436451244842464315742898462109831046350004490573896967563278388374900932436081199412745644316105178781272735527033432267558810828955432115779148736469593707081199542154029376748046082148222019737795082710235566450288386469870064977269662062044774744232211520534218402400367090604620882192690275574678928694159488503250662048551430457900953100150499478413376917854232142691216774903835202847752328503362850637138793980725609033293890636017766312340651205804136010798423826294736458831968668936425014059198492136112362902861721085110072333044810778667142858093653353930197168271032710684662555653263321369901444251550673829187366437932507172689897799554870105106010458850567612450002540754714703572298791179835942953036252919419797576752543774198993868445980908674361096635867533431830867293899507145384407711176009782813249626921186298096039242160743982362586643974222769191231698466871136753620753754642717711501322009002504582030753291027588328136817350976824365920001815171084639230388462219410028356388155371228715486027687171392088819714136745263565451896186913728431181390364468586544084484499058916851296602448362298866766977507289759283535199628830448572214578941536873088984985544244685516729)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11463808174192793200186043321391099880834092860,3464723423825402370499308311307266343587045470328838687059280263401279,11463808174192793210106490368828934644309446636,21238733177676421127795481767772110218933403323954720495986020550935657672848871539627445392973063593934538112796864011325439]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 687062614989917433892331376001330046108362377425410635006079659672420130925463095606811011207524051209075161491773460731499199685198159855878220448162869723784968305928654134352530017035841804788840098488533667294773596189917120096957073042825675229546530816923097145185295034144621664000587452270856096528806536862605671119161787284211012668511193964471602625415171079473573771799294932859666199995205298264837801446930371944218555711370396813748251406106767893105859744416545168158102371702697498690671344501338151370981054293046325346910785483063670484379657789549447414539958589516743559602387786584507396996187343404982931704839005573785098891971001783026208306428482173880246043453739990284552815410625001689866391344209916064095094526817416552287270893787522391782207538861080517776093291741516029260005654400818919643612187072270463961734511670353430749082789036292161795947816346453129991607246810249633188495784138887552447937750508738467664590415418155411745487305677705557668120555643510815707751899233452050860844655618297217485040687602577210762498768671618594997638129361454083944740566564490719321852797118815834333854856751965144472205748638364485846097245723068434934890785204929716444324109930202807342159197490365969158051437154145733872398017274340010250056769481187464739639262983355736405529343691553174357065311810217625885627296984464697716851319765803953032406218778198042971990511581653977888094843924665095093225173753342506416756793671535527873866331473357814412595032550010443344753171930169619241876785726008342864626466980299188560217282403752022932696449733202899622004931604193963080905744836727261889167713782194369459806471238920870262596430021181844907294807847127745126357797128615196801611056658363874771031881359915303732553902834049334894445408362066185137196840463430780895538537295821531286181850561828331924557518443869445131614944558513338577333854286916376708940337653299140613194952240788307739083946919369172183801378618742740297410807436451152022711733388856941636007602835432826644969991458452606983267448593667527892516913521565975005075509625234675276400715621483446787149319816012690980766754097079525519531356227574786857801817405072348593362037059695726559369007413274022800984610558484338837108141602458077887198545641971934493939556805889497502439666984402046545269495765168873626080865147048532096063757611883952532951346301795120616990500830304189099408076348662200636837704489663369657156798232251523621263214412238732470019191235235200961310291075955949686466874375744036431239881840338982298728413441873741850805567776773097260570595522019097340818201784828036999685211033416626905526691821548212944875689362516840200100280599339228121356828678575287497011274794205685490050704881513455973948790515722958709)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1399390646263768701194585366380746007400486]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 39 s32 20480 (Replay.Compact.unpack 39 20480 18594946460149478607945116632917845053106219454851273863891384167067516565866283519536718662762664447088138098067880421739709120776647913334423044208675855053439754026240784579106301534103693628511124612740040)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284182338227751047050991949172712067009511711355146367513133056 := by
  have h := step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))) 20518
  rw [show get s33 20518 = 231584178528552284182338227751047050991949172712067009511711355146367513133056 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have bit8 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284182338227751047050991949172712067009511711355146367513133056 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284182338227751047050991949172712067009511711355146367513133056 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284182338227751047050991949172712067009511711355146367513133056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284182338227751047050991949172712067009511711355146367513133056 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
