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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 40133852274697)) (.fork (leaf 79791760605864921497911300) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 44532435656719))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 47830836371475) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 85232590957988797898440714))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (.fork (leaf 51129237069845) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 121506572181645) (leaf 6936696433977169445004)))))) (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52229017165839) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 55528894275619) (leaf 55528894275589)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 97318121824421)))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 101716705222821)) (.fork (leaf 128104984289445) (.fork (leaf 128105521225897) (leaf 6789194545579406164104)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 58827026554915) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 97318390292621)))))) (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 97318390243469) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (leaf 131404458762415))) (.fork (.fork (leaf 131403384971431) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (.fork (leaf 62126769446929) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133603213615283)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136901614182553)))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 138001260044443))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 35738222026805) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311901) (leaf 68723570810909)) (.fork (leaf 1564735) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 141300197744817) (leaf 141300197630113)))) (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5302198343) (leaf 6912811079)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839118407)) (.fork (leaf 6912860231) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 59928820162635)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 119311307530389))) (.fork (.fork (leaf 134704738771141) (leaf 134704738771093)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151126)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 67626341195851)) (.fork (leaf 52232909840411) (.fork (leaf 121510733373595) (leaf 122610245001371)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 123710025162911)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 1843297) (leaf 141302345490653))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (leaf 141302345474265)))) (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 141302345375905))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192058031) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129722695729)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 141303419363565) (leaf 141303419347177)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956283609) (leaf 141303956185305)))))) (.fork (.fork (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224719085)))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647)))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089889) (leaf 70926621089857)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904033) (leaf 141304358772929)) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 9482770506747171700928) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3326223) (.fork (leaf 3440913) (leaf 3457297)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3473683) (leaf 3277079))) (.fork (.fork (leaf 3375385) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3326235)) (.fork (leaf 3359007) (leaf 3473695))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178789) (.fork (leaf 3326245) (leaf 3211559)))))) (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3522869)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3522881) (leaf 3547567)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3211601) (leaf 3391829))) (.fork (.fork (leaf 3473749) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3539287) (leaf 3277149)))))) (.fork (.fork (.fork (.fork (leaf 3342685) (leaf 3211615)) (.fork (leaf 3342687) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3211625) (leaf 3391851)))) (.fork (.fork (.fork (leaf 3539307) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 647175) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 125357211287616))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 14228774996)))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩,⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 57] (by decide)),(m.upC 41 1 [43, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 3 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 5 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 1 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 5 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,81369497767951,151742536912912,310099059052561,327691245096978,433244361363475,327692318838804,433245435105301,362878838411286,433247582588951,59379802542106,332092513292315,340888606314524,340889143185437,464034445496350,464035519238175,85771840229408,94568470122529,367281180872738,376077273894947,376077810765860,499224186818597,21208797222,27651248167,19596021800,23356477481,27651444778,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,62015377458,62015639603,57718050868,62013018165,178140481753143,230917039886392,230919187501113,230921334984762,459649822396475,477242008440892,512430675628095,512426378563648,398961164933269543421546562,55572860995,58794086468,63089053765,55033827398,63089119303,63089512520,63086891081,34536232497912903700555,239715280654412,204529834561613,239718501879886,459650896138319,521224621297744,521223547293777,450852653797458,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,56109797471,59867893857,64162861155,55570829413,543217001664614,477245765029991,472846644777064,490439904563305,543216462696554,208932176760939,204533591281772,270505364787309,208931637792878,486042931925103,490440978436208,34536448719079703908465,244119770468466,512434434576499,525629111111796,543221297156213,512434432610422,525628574109815,508035312357496,543222907768953,525628572143738,244120844341371,525630184984700,521231601340541,521231599505534,525629646016639,516831405510784,552017925083265,31947657346,33021399171,33021464709,31947067526,31946543239,31945494664,33020809353,33020285066,33019236491,26576785548,22281818253,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,67383169177,60941766810,60940718235,56645750940,302267762492004626020765853,274910391472286,266113224183967,266113223659680,266113222611105,274909317206178,274909316681891,274909315633316,257312834621605,257308539654310,556419732115623,547622564827304,547622564303017,547622563254442,556418657849515,556418657325228,556418656276653,538822176313518,538822175264943,538817880297648,279308438048945,266113761120434,266113760596147,279307900653748,279307900129461,547623101239478,547623100190903,560817240772792,560817239724217,543220758712506,543216463745211,279309511921852,274910928015549,274910927491262,279308974526655,279308974002368,556420268658881,556420268134594,556420267086019,560818314645700,560818313597125,552017925607622,552013630640327,218839483159155665702949066,4107749085576597708,30507002302834934255472677865918669,2317670402008590994683928187088,275657520292919820109484241,2416744297419774144177620947154,295012731564574974149791956,2416686261896018120986900336853,2525699939344351588941450088663,218841106616742743149580506,2476109802223759511185823535325,275658258667057333818495199,295005647204103767823323362,25962752021863695240977312612389091,311907879299243541086212325,23909610725211147210982,2416152808,4026765546,6174249195,10469216492,36780085486,38390698224,40538181874,44833149172,4026896632,7248122106,11543089404,37853958398,38390829312,41612054786,45907022084,116561923903750,116561923379463,402469848453384,411265941475593,398071264547082,398071264022795,411266478346508,402469311058189,402469310533902,411265404080399,411265403556112,391706724319651455163306257,31289353326164871090450,33650536567599693697299,394124871286943072905269524,33945864629959086248213,191337842970902,472847183614231,481643276636440,468448598135065,481643813507354,472846644646171,481642737668380,226526510551325,235322603573534,222127925072159,508035851194656,516831944216865,503637265715490,516831405248803,2525699939344351588937154597157,101210296615,257527913381994995692802345,2079965361398734984301899256107,3179184782133857213496648732974,116241502511,111947714864,110876397875,473913975381508598435877172,494455678061052546466844982,2297839181240535331792960917816,2367220645020199975997378335033,295012731600610359648588091,2139382855178826834701491671356,113021456701,1911609144309427916660282003775,116243075393,301056917940763964056211779,24989077512599129068293972283920708,461828554846805749273661768,85080409585223917500413821525277937993,3060342529211794655077981491530,102823137612,102286266701,113023684942,28042366043830084112720,229723062631056051436032337,301057360662582140735721813,102284431705,3773395991840173693419877044570,696981374102783336584288512231770890441051,2466273990020326973536880857440,110337495393,1862087914042038434918423728483,66464969889521584183671066191439466855,478750269027835068952154472,484784271504135513069195626,272040926355635695628194155,3819501137640591725,272040926715923665818489198,301050571450086497807700336,308304126367774272855937393,2525627403204806843238224007538,2198811231504886504404969623923,27747218134252147839349,255110504842989654262878582,2991065041759606170366186557815,8600633083084024076584563507335548,20203548093857361500525246817014145,470287788290532664729211267,105505984900,470277161668759962972721541,67797605706495997883648211980384342409,301055294375075096216506764,1881890119114936044387171766669,233350725533615477018628495,27009186215327559356816,105505788305,3723877189608053071708579172755,461828407236833154376339860,3763492480381354750471275680149,111948763544,301056475002715806500065691,3050424501049752422387882791324,102286004638,3773395998924588214412358717855,111950074272,4129922732009881355041239863713,3793203041324257920268678074786,102284038563,37634727005355653271972,114095002021,102820712871,112487010728,2228539926482603772240298643881,284125610047548079492993451,295012731672674566863458732,3723878399419406515654096589229,2357267556681259363553881133486,1881880445346907620353327534511,3179184781248341435960600039857,302259054529800367040696754,1733320387077744279796490441140,297430878405763610013012405,3050428136091370625695795515830,2357267557714277038278685790649,24502408684908899884795727566016954,2436495720376259463441191571899,696981374102783336584288512231770889916861,3763492480381408740881655828926,195869154644657168963539392,146230333512926434292435829352474808769,101212262850,29856974740725743986936144111047108,244588337076039802588686110225809772997,3793203039553154298817187156422,250271259014906885795516873,36749967911737675616715,16877015031739133515244394089550284,308312391481982579375968717,4120019211105230444888229417422,301058836456188620449812944,4594126867935236564,250271259014801328384217558,24989077542822864908519858592584151,3773395991840173693417729036760,70456386216624323759461067773664432604,3729391757939380701,30551177281039104840158,372358007887384040822149600,297423351269384840449135075,461828554846790351815905765,30992789678531565876414272769593830,30992789678531565930457468298039783,479948568225676996370371049,301058541254246842370396652,250275687080299874030621166,250273620792726850219020784,16795578380566678380604088841638385,297423793991242607867564531,2466248599331271899183405896180,250275687080264684822008312,101210690041,673539250179110761086092225373427720200877284279456255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 292000768146636749191548500212461175378271018043719224674936942556915756718461223971498762958242804389939299736075240632127168740254837788591940513637303536670163920415013789983499739273209576744302602605889544974043818544021395742184865705803318446155964737627290697963634349353056199721821487116162075081616581577802325442747679664398096915505973662828442273103283807223038995790024962525015889387869521586168215415058976747793218396070299385336942693727562791708123852809152879504950297248137750017476059894772771612070007355286612632476823735614922867198693038315169056128305108347835885173144347427053156091291215302281641478400531803956262861542575218928412889866336514092968522060417807992815447016172506339185501008284091371520292827524421996053162270398293571814195822496593284363392140116023665115159148369910132126888525006545437013887451268259809180235196692496998438396119714329902259062674410666591632090650924450229416177434975136807567278016516466553838967456694967887728474933460148255044229910727993849089480421453344514061767172845671990223327917949872938027816199849161629077762834300910140421248466881175122437299156192381516400371397957649791923385191897907657692026374244800818362242289369092201384520192287816155914223696728401465260300599821463076033980253426313071207295805108118148333572156799513457351992396651465896411578616352273560235081744978615171485208182352997230257852395738275990206018204456249640464044842050798728978710275250183890130025269620838866084438021122821996527179096452952531316737721900101898993932560110917145996364548370472287919628296189964259444407849898671068448745170899969914281025268525918416478039643842584374717095447810113670690592266356206005970855607754419145628929244901530982344429067520749455220733634457584241776897945613306740207878893098843381276035436723592978017275597994915252193223299732283030822626312780137119273617355526853418031810548956947048265971681283295039276184739793702554650390153291186620047922205176815083492551197778059055851165920513904255318434345440084069877673159547409030964543515554210178184326488747336385570709217960415739752727575408488416457141799829049269501397949918024238371184391879709683594336380247379631746303515195004674464929407717553126683064075070930100442181198490168824506718454617416348649942563316485813254354532718004866351220462951260684830278596073065303772540443333853733831082674362290987897254539418652087273413097863880508252323889069805040949799675961517347321772207206240144111636944569935487424841263426449464983445756128300444644033272628381338179411278874606455931622960892477174139743992034289342070965926061000903979714193740694705418224342430334176331331938033640425415900346909305051223328282764277692182774757216361679782748405431308998070572022783875357355053334515883964693798831016999889288112328040643311527222732697724376675563633286941984770716393343745052910111799105111685886732955882934173265742196779954307331025044165852204999163934314274276246694938268127166429129890834306254779931849973098715889441473580576787266208381579613576856013757148294682258519711509408339646775561971036405107754003857776657359809923706424582295035550229772492656999027768018677234393152364131032257328276755743934753331129847559639679476797595194564569514368994602223678352998116277224497076162923348836900785717453511990290553412219782884359234609507740257358246577082713335439806654012764489689584529307615452924384426033314742740617763789502377330397162493892342803438653174804221713607170203900216985171147246112054973734398608329999138110862491279933290353263993387392083915458084728085542515944277291629465608897605885584703882264728544198043688678504868670240931207230043172176528767056741852143245650417251617745913411233260306721040454323985353026039884368496578886230471358290906367932870039406249577312971812984371263463978009503763992849812452571086026346927649673584823092625461920665792575261529069428389821332419841991277422011705928559191927883864773395845101594794864715117916833253151769407136654562930419975643737456088188928479601881219387130223552957478235319073804375553381207365323911327894140016686928096358542346074238039610876126308862060322639536358811479814985123818370097805653847019222629320973742880773475992782099741833068325110012417399476750568539717844751876098)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [479958604479581744309408264,70457359891139638563532955323616924171,110873776664,86177714713,696975387951878086046353748768250269405724,2050237872838043883944055116319,116242682403,3773381483992360453135567295014,23204007592447390939370031166296615,1911609144309554032844085170729,696982703574227489305465605738508566008364,37635861965243678429743,302259497341767518455140923,24502240263406274219370601326875200,3783299521304960605267365433922,455783925748717205942374980,2416735828444972180940004954693,295005647204108173386584646,114097164871,4209150892753042071183292895816,696981374102783355927101626065835537732170,195868859424670205243167310,227305210955793596409877082,3723877189608053071699988222579,101209379444,31289407195608567812726,276871759909884336914338424,110351848925352269406626803885143671411050260402826,1911609144309427916661356008075,276870283918123871910335127,30830530399284500837703066202313369,3723878398533908688737902826139,1911606725867618993227567108764,3763492480676610742045980365469,13470989573612521290281505942024016437256327840,22068380834827200363113491885986465,115169989284,295009779797257591102018214,99386839586543270744803880137296489190556854325932,295011403236850093464883885,25962752021863695313052498836361902,11463808186156007461158123381175716367790641841,769323144486830187493845853821697113781926268698071739,1203382022932770409148087100949122848658109,301050571432061101766021866,769333010425812446069437877907593705420784101517300556,769333010425812444740128712853255235548432041363510188,102821303227,3793203032468739777818262508476,250273177998804856796091332,3464761277059281564489986584440211955293118241442772648733006210929614,3464767863899036173775511009215648788756515713975621164173244736345087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 144871554268580944115470425854326123681898841472755716320185908409880737745635008006404011986681859840214507359468278466399235784544568395736356750456045541696961774665188688977438518818641615531309748341996863610213884630238123364405363859409519468242340500360655668201711375579831993770563996953021986647395478800443929116028142082787784692567011845711957303250137996479338880073707598790055984953832202284423638974845550519501138982311166887101489202280275160632491716729191487928854062439614829668578579034919474863567029867885051158072325592852724958743555623480548051374469346397360755673459166665067375756605779817594780131013109071258478699662046403948844494766351819933630418052724709112762715968683316130837585088628573946142821646628618617349161567970589861940376692067483123783961685388468238097433555382753772029136848601145119935178026538808896998376913353129909851869640608685359788463025501968150377677952734659201648600800832766023233254379091247392345848376914078531145981636710007093362645236073445313593059654437664091356791077833126328715406296873152869849810305779285382373884998360875732886235038373852488807438327970333544977173344175237248009095465132841123464683324153328995846887100668960184461299710140944484147249331925479289029257417234811311528294765952519496394773555237609627177537535551656064411939910754771071120535441230918930811867472811741415658539960491085089021156553775284507366476581987142326987376794706633720722291848377143709380502600812183511547149467563754125238040043901283514032401271007933815645240330584784615813488444342914219938953250486419620779923813239734641241221620140995379131887823706802625804447969876946616522585382644402713178869564602903711194384517669500893951077247954485055571900066170855910432120004685618958737550566193393806203226425170906310657270031054249852829898217423335645313935591407716657956631722830934409836167538974599186927617200417581051239157585956531172602625848274934420294598873503263338782711002201976700052511258830045013663778419368885085235868463331168037248683042397086507133788307639330162322221285412202979556867211673823021063643062847918448644911677403906834201006642731734215326071417795897336337410285436571665131777806123898277373213037925554872307654613273330402712319324259085823568477235205990814872939687381716500982365168170702410920116031853267202739270217304158945487383128830497633345351685546873981970440202981428179056817593950926009536720893067544297584304310305827120931556663323134307850060377022679293072372088773925336683649795772723000227849131587125711767769345779712293709788936140074420109840827630230873650899530207562595261029833810341691247256715027776309121911824457926392502265824821424775133655718833481360125893450506305800236133487646920475314777154567865064373263474595447996254316775421378517319779280458981945318666953448631213827816155488264018696380271989964542161622034811669209068868982850719374209899639620100788041876455006627826048135920766910632896525209422033306258812527168621996248235822711038513175326596623067596469792932944)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [301050276356220114594731024,301049685988345562901713938,3763492480381408725488492254227,213351479155282403686396023352931914803,30506011840789780536712618435155001,162184964378319173067663356096038966330,3763492480381408776077034001467,257528946742000473762337858,2079965361398698948907810526275,3050424501787622185336264856644,305885979580639835958940757,114094019854,113020540186,86176994587,110873253182,295005647186089369313842506,302259497341767517918795131,2476107384224474260752938898812,305885979634683029876970878,302259202175810550217938304,2268127411667032521142139196806,461828554846790343225611655,1822468994867658184605565195656,4169536812676645655884194387338,372366714822651027402134923,2416686261748444168401519416722,116241765779,36749283289818937464232,67797605706496000835523644320311875001,305895129976429694563030479,1399390647724122004535903733053676313777639,34831632655246777521641,3050424501049698372594478257643,111949288940,2466271563903663596975080740333,285340734711801393967175151,696981374102783355927101626065837685216753,83086648750900355681845256572353123827,287123632921345234632269049637967238646,301057360662648111433389559,2436545287220325404174139561464,23204334447303388507430738125690361,3723878399124258614864468776444,32470161148251430589950,2228553225847193157074456024575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 140894709324842442691412858433292571412030354452293241070493054669820118531818545383859348152361933202722686116844125792598370879427101138259909605519226009836162824790063062203938516026435607657790144839128640773551607657126902953114222902678116603404638014006051534337412605824044174093343527928775982441752538210654030155474552650576612989487485695125027568160677234546695473729516090181765968552333648412600129643748240401073600667558506494218937725457210515604351091531444408068863068555968219719250430888732679167237143599401432291788172515928885886703272136683537483812905985965450954316851325935866951819513234332099533248746206555545933610075279219501638324330250695660721218402725521067978591562084648282034313884190196688612064373748495669631515145444989283633981855841010226832446804736255446683641929208393462862447872347172439196413675758240987664600365751327635935947021795724196321322639119563145909772558727502323846578579865510194261569640571394448079877883572964634257126870881212509492353951597555910819491770813107038237800590527242895984556707711109098114754871152709242421095563430440047670258096677162358747807364993017481552559016453627557868251622279860113721608708904168081555417881778274712448074993672869681762620648013947546301335402142092700697270793036962081880519747978218065818182787532259395871796477413457053423751730325615369119602665252709114818763225683995127458121522944073460367941434281918429807914582191139852330069341131911423292152085510311717750564591286200859768673745667616263619543318055743021386569365693774928455069348829688942829564669507069723071773027324943394953061427207435477601150295730271147496722291507943310512319089957360201845987165267719453283687094833093739179184184162776885174247575300326359883139994520780283623582127619908427726790307732731380806825496963343411259776969758923967437490436804750816005192298813465399673841742560699670141229029746058239461239171984890051393355173265477672706416288107995542001359189312231825033899540487375828384959323329679648799640865718674244625890846921564791325830241325622047335742095636145374230561308545097701361725972430110957674742744180058966352745717102390900158754649895724487737601359621574510535770465450775281545989666577058014393206940288726584331177496169975341181747589280445274039368932848140265331324935547573534173322280585582781499732358407666359183966886412085973625346925400927568712284310260191152113283896068201297539437123226356662091464623520222729138659664784159600872873054572278832266142542458234998831667871340383054037845010878462647218684734531018412335411951470993305044469336497372385654915583372414434668751654865177473077380130716514755421935846198262670919109503769158630607575657635147223967516899151008354523621686531518521541584698178378914397067868484776695022536446935314927353808184163040435538220955929981008476807700070838823462038970328722564260131565957025638903139738625673349498050199472119196942731815888219812451506779069437076962550368305899323458403140692764380988529880773427412632200546557)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2228553225847625515833628431872,454574999821002989960435203,304682956502802060767794693,26043881735241000870702729293338124,696971400267890731298734947268478200387088,696981374102783361978372380764608531011090,696981374102753647790356852824752967390739,116241962516,3723878398533872701733869458965,2436495720228595412469614745111,23909826915584906827289,28337117550869238257179,302267467254038449236809245,3464764571885658801513071317276280614794808425739364248141771446818341,33649779844097590302250,36601258895891119216172,23909718829193849738801,2476109802223759500190170060338,2545476756826886822871376991797,20852545587093990983670891913942582,34684040540910610683448,422945697399953499047369583327319460524486465970965025730214630971,23909772878986988361276,32321614270791040505406,85080896432399606458278514808098428480,2179001774795568617424694122049,15416493386690639906371913330038341,2436488466673677744489534002758,37191554706249824998984,32026394321216353146442,37486702611429177890380,470287197922664710911759950,459410703171527897864083024,2505892906980809658449489991251,2228558062140731399351327823444,304684728561435151883966037,6302367043769875817626063912412512968895910873767926437467,6302382013201020692849483144484919482032530786074584553053,6302382013201020692846157072688927494557321450207713826398,6302340108660476702634903817915005626272809761147633145439,769324972166845244374622881673501028339289848924214880,6302367044866180495159252357045005531435251526516277122657,769328991653219726535311967735343154737525100002023012,34535439789602838222437,31583672463447323907686,29517529023204852635239,36750039967126250624616,308303831273912288226481771,302259202175839138057459308,340930363831955191593768557,336094070185619924984600174,319167042423459685991585391,355439244482730615270086256,423142632912737698656753265,423138205676134613663028850,308303831273901293110204019,233350725623694065024931444,308303831273901288814712437,253902021312832249476519542,282918750245189330402219639,406213243949297436000261752,295005647186089374683272825,253902021276796855387788922,308303240906033340366493307,279289906697023172663088764,3783298311641415378067088447101,35049271596843900279592537636476542,4199191752552384344279103411839,493256788495342665231177344,493257378863210619048629889,4278463442890525758129441543810,4278468280955347790035913348739,115168220806,4129915476241102157048018441864,113023030921,116242486922,475112864947218479671547532,475123491568991181428037262,484794898125908214825686672,109799380625,109798987410,109799708307,769326433668504356007480016989827146404845438071346836,769326433668504356007480016989827146404827845885302421,769326433668504356007480016989827146404797059559724694,769326433668504356007480016989827146512936227174749847,769326433668504356007480016989827146404814651745769112,769326433668504356007480016989827146404819049792280217,769326433668504356007480016989827441768927797584467610,769326433668504356007480016989827146404753060571354779,769326433668504356007480016989827146404801457606235804,769326433668504356007480016989827146404753069967808157,6302322144612387684413276299180677283303433049476632549025,6302364052076024206722942125340224563658041740742597416610,769326433668504356007480016989827589342880387260880548,6302322144612387684413276299180663983348439785484898277029,30255578934535570724518,34682797512225863112359,4863953572553266858,93911516557543508639236476046682228519069919090349,93911516557543508639186945146778989407382732674736,93911516557543508639236476046534420379299619411635,32470161148247404025525,305886274800611398999709366,301056326636048318546351800,2505892906980683546669371758265,3179184781248341367782288168635,2416677798529620899475105158845,6302295192693935495353345734895669406603381058218103281345,1733320387077744306186111588036,769324972166845244374622881673501028519484411553912520,6302295201462989942613213314285155257421666480291338131147,388084079742198385351595724,2436534410725430145565474789069,3819512132756707023,34240472021809630516950,26043881732822558899625518589286103,20447046011897116604632826269275865,34240327906621554661083,3464738239995405498839603238553865205822672425912739776190753148507868,167502525477800362327216208234809530079,2347406355559875410397355841249,302267467019816075650635491,2416739461273719753907621893862,27156778182317086840552,6302295205116967048839633378715873061791438429455413286637,2476164203885642158507327035118,162184639830051325739460439622682810098,769323143639396422772462952502427305997372711322916595,2476109802223759500195002423028,308312391481982578569746165,769323143639396422773193218295452938244792555767469815,2773168248785530329362929948408,2337458099824385558176601315066,2436525944407211570107343935227,34978161647371867461372,2416739461273719729718365951741,2238410805652363463629657446142,2179001772729533281170834888449,769331914522689919143806629933168087023384833251743491,696981374102783355927101626065837685741317,6302322144612476800281119551297502160534433774466082674445,75729799970727545523862041316817633639645209935001110085572382,51628402314330787231358900108370655548350595939312130369918752,31583672470044662273825,2387020430027524740010880538402,2387020430027524740010880669478,769323143639396422773112088653409782766420042567784236,2079965362136568718453262358317,34535493832798366832430,36306615475246240864048,2337458098201018016701543388977,304674690433802034132424498,19148892559436573398894741836928819,2268127411667122595333709862708,93911918172415542251389720608552462286413890983734,3733781917667456045622029195063,287759176754973586400646968,287759176754980183470413625,769326068471539103141230575233391975990298896089093947,2436553755900015493231129433916,1822468997229237788991648175934,6302310171990930117174809599107348956681029798559697213247,295011108088942715088803650,2297837972314715717163786213187,2228552016921805903403476981573,85080896432399607344587011642351163207,45677323562231731524274072920384882694458347558728,2238416850724183394544560215881,2357267558304572857436169508683,2436495720228595432264582240076,2297896001934901052658784933710,32911838036754411624275,85080409585200949090504828480282990430,2297893588806168727225953851231,307094757591989314265683832,51628941800665908967520637241673579751314882579791675573802874,422939871709999855866529217862793622908898857200158891726207326075,6302295192693935495350022096969027655059702187350321141630,36455018197933184128896,93912497991788045591599830705481743483512997418882,2436495720228595419067758450567,277154422952952319775224271699652515721,297428959638095568348845968,696982703574217583366856150855794340370321,696982703574217583366856150860193460918162,2357267556533577324573147830163,696981374102832883207163850541287111137175,6302331125540261369470396816998997595101398299556355381144,114321721037147482059984202967483029401,28042438110221288937371,227305653569578170133059484,6302322144612432198790722490051219089097888477743070713758,210378477368560881979758495,207956493658659112690784160,168822178809387606603971444087015479202,25962752079892577412441265270200228,3464741532411228570856559381198202414744613506959939801648109622532005,2476152119645536931389383808934,51628623008655179436441615043801711905269067499288563063068585,209169109619915558012524458,2357323175976059072650696005550,75439314863,85080734113695610434880810926968805298,85080734133492979066594167933251491768,51628696595393059718959257754247559058056403886754001937897401,264782796933714014039349179,422940876217869127461269710894495429282711945721815374513764177854,85080734113695610434880810926969329601,422944894028972173149037704892705036562677034841150573940607162306,259947093583189105867265988,30992789678531565876414268742539205,769323143862409321934988336524383543976363567653197767,301058541308287839143499721,691536856231969060364920366684918390986700,307090477604956506113710030,229723062631075845329590223,227305653569584767202924496,305895130084535885419648978,268414002169590742817282005,6302295192693935495357333418883024154222092479400554928086,2436487257009826217531498338264,2228556853214911784722152953817,3892234614885201898028365322203,4143813095423580124,273244834714925284021344222,4050661917871631396599383660512,3050424501049698372587767830497,18243686561002328203015378067816971579464816613,18243686561005654557808087485114705637470836710,388084079850297963568535527,84415795567535305761764876140239886314,3423140386208716780,85080571794990405781694210867874371569,769324972166861569952785942740829436649646147738408946,15659902110184457077041474588219390,2139382853850535154007498987519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 38893624324965236653308893017383067469231554338970791815513550585954069412668782930129029049774803486813079319471323892680971190882087612097679350020489237010102860736851337631806972595893350961041590123829162445502191986615440039618865966346181589878104255347299100300208038014165772995789698123076437424448402443061393885831235199440888074402322056971534496175073366429439449773465905016090048176970631246551981559341311455446409222803886434430421702461027657064219114488241772398696033383242702302442705683162418143135397926692026231917051222514283098512921020763931180800191082938066710037803191395138952550761484424576750270373595518405012303135200888022827814869595951361322782494402594984997235627021486609730962275187656815088546387950147820510129287727439010332530851149775457772458603340147955786431538773709112637009069696572541300372973976389296504519253562564888559431583947544038412206190574239672671775025465853964821143218266360175982289390272950411822401267611921306141968841119342515286945874511052571457903323484179305835917621489222099396655948427730498762968680114072763129029979307955035710992681638549035812612510587370704132116978411818783809293451846054310978236608953090176778965736807252636671528030407535651413809257556439171674855470102659197137472208701034791002760800768651290130872624250974936797386079820020997387612679742991385642108864757959427938457575602387875624553744487046988451770629741905980205052678188190826766865752349288738315365898137644326068477200683911939059470933765500831550167245748626506854149357454907777478149092592683702044792336917324816758144332252663678495955030018168850816426063651323555489354044926360907804522082780556159089253096789620364105720854139934945949265474618351076837454898461777854407736538987896514168198826489613722572462416885614919379960610434988187923040171235815919947632980854606508365854000001586143335871663840069556755211268068173659731665291331875908116956246803752859800648496980875173226763459439460203299460734517525887396187347815135817026612272194162442508868613175079485677663984439126636242359852226449262926426786197816736595828096518769349736795052749540429719509963469851126665877550802007460190484505429387140237245418950869827068317446165073872270514666256758677270505971335946710618089065924707650637424397295770450239100981353325146570809126293381502655501287696036755589111597203845017327831791645683048613335321099450965543261287612455439745589392388290732044097700954055113138713667786691807091990252166589875642831691840413664329972166566342356832117174011489331180560931912087109548881626175789756482701834708688594796390881816085245461611980553884276387138065859798449384880730535169245581380529818581361414112722879163708628150024569687122519481840625636070960876849601554104866910127512258547440193102088442436238832858293510230272282309513861333562168223785759084858553451788127941954438803408699096799149199122368343831840664187301859593997282549099124285369140102557241937962085907654709244868384323987221680524775282084295962471036332895466965737948958440784510294878517942211014477515235289377976499578712649140995821594442096813013331140441788001844573220492740595955007393909217206356016571093173953542766241889200716048834624251355602879468550415023709551642430486769821313621294730872540023286712784278173487329473487301986221441161082772937283565102939785419430251844220128282550419455273656229151558880519915809768377208702220014897224945620978108552355371712929519883971847931622359930630311707122742169160991073150319490349093050032998757035727552527025519978516719812472468600405796925194732888787090744777329732916339956326759759482067680229134237834600374284000661335503851350772742791208937791105518155526958267468559688604033905180634166515792368357621537905193230763200182471754805026921903193949604885640089426392311242033977394565325782991666379492167520)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [261155133526676654541412352,6302382013201020692846157072688927493819415658462312798211,23909772878988867475460,493260478438632557954406406,34241282748907394603016,257528946742000473762338828,3763492480381408725489834432525,93912676397752292292576532822973732299918768740367,6302295198539986667951408208123773994697045273058244696080,6302295192693935495356004515475127212006163524766718629906,3723877189608053051911195858964,51628672048511756394066417059853196405179773041977968288995351,2227012519653604516969650643044061765900312,2832594202537151925979143673881,24989127097901136677734560738088986,301058836456188616423282715,24352620850743750105116,28485195987994196285469,276872497851704879334332477,3050435381382074904257051629634,305895129976429699126925383,2228504864829659626215131322472,422944491828468710189345062485252685706506667371053297175367129194,93911516557543508639206765485591769393493458688112,6302295192693935495350022096949218195251331300386498025586,305885979526585640750291059,308303093296051953671116916,10304702164991035805212681543063675,44214974365898902536844484252674918008472383723645,2416735833167915194939288623230,297423351251352848142473343,422944693210810377437840303270055359581319255729720770531320797313,3050387024349290319090063022210,37635789863667294771334,297423794045288006176938119,2466271568626570575564973414536,302264220284781517201021065,6302379018949095147249519655826409808130777262820840315019,2228552017806835285576793921677,2228552017807249618943145875598,25680714304861597833360,3464741532812840455337081604124993415460583889699951281385108474828945,769331914656494388341148375105008587303564411867109523,6302367041942463520410563305292417578278051225072118929559,2436525943521749829172438276248,51628990840523216675964104708778359423480267644264925065779356,84415795567531677508404396564602951838,2337458099824475636768634411167,305893063778893483495561377,310731423838972927658334371,25533338594227804313765,2139420334093258523610739644582,2228552016921805903403476588711,30830500685096632955841576960923816,295005647204103770776639657,295010370201167567222085802,284125314881608709078587563,51628402314330056435916962864891690087921026315016482390939821,227304768017763046341253295,3723878398533872664338930374833,264782501767774641478080691,2268154009510857614275298367669,304677643984709769514195128,2436545286334863663240038783161,24501794604991983818438259325311163,20608780322353779587519525737076924,422944693210810374879587957185719817201658675857377559697859942589,422943688457640049098696106598649256219710682140367864169844054206,281709381649664939238496448,307104349142302925967628481,2525695103493445145635467237570,3464762926381027932495881800472092811401523666400519990554027439298755,226094366260204621716723909,223678285760878498477250758,2436499348039234091454317664455,2545513031981398008878019090635,6302340108660476675387723665148640601842565704109715232973,2060175245436675758910058469582,93911918172426840689353892393767508728785787033808,3464772800613820625140547868231685654593688915028189610222630934550739,36601078573765005842645,2268149173217337386396398393558,243021246520722781740603608,308312391481989175639513312,1822468997524277513190264510690,1911609144309572031850236909795,297423793973217213431912676,276871759855834540557342949,3723878398533818590357076351207,276872497851718074279172328,2228525421439308221874971842793,2179001770811017847711100737861,769323143639396422773193148967182927787022529552849245,295005647150023189973277031,422945295861559954606031611631921937650041422555113351229706869115,2069142769780992557964132143445694497593728,92082632356658515205127754744177843265831082695070,1904754563283152142978850957595690346898421236279663745028640068740177549245323723,309392423440851077982868036686556978571062914102115623621664479729,526611679766975400783126697440832072261341206250738617093693676026,844484388877801696881884023908839822364772659965820762498511709955302433879754283453216663229366981040639]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 926458635177782426568836521193887876928771618518209858937120576721388448222390113375088416537007607990258081512744403507278606581963201829550486683946016882125132973401111719577185983158827509315406195667570977174286637900769796759520405129478424033541603771393771822556819346560354088529050931148796631174023813384845912298800921158526136979944867810385018045546478311936498743181986210071217183761425424063927852339517252965927879577265947386420541758032834145249409543968716012531415378485536244060682014370600589972788707204249900823165922651449777928754203392572140644044264163018778001381370520020244055940769673219272883003314004806930124643466919278065765290497695422277676876418992030421825776838363687452951122526428971180379303438074729565202503213046997131925100189949754549382497303451141948675896196621239033329171630138856811245929863070283223799355564405745548215485266891066806753674424360190445547218922718364853940219990004312185232574001598081842906809161478928658948590347331428459569303938816445398616803313007393918020242144218250193275738214743933478603344044560286168008098064334525465872897774961977008682900643852324942244482016030138683808611250753988623091990871455803320228737647397011461252135760353995148498273900293734827235880916877450867478206216747502771134428179408193262600916681028643924000703209413501608733528082212526494655253815891168980846469151663035912809572194174508556541501978407144400652302624168136371631758900871265745808321057948718294751088429968051514843474149095484332798625588443203579310836962067593127720322164204416415172906256882058325094457028423869433838789422056279437342242590658672275796255185219582458301716328761888452226495028718190383889297235471560450199311511172749157866841091515647249643753225719939229691929736858207484270756859522934094764243272613372700169548756050322132303002563292082998794049060800142181291307524102888136718479279290607863520933388015532342261228657453652875324108782248891561178662728528830812992296608917845508658662428219653284400619235361625461657335385041663278862794307357070407989098014164139231056903925521351267271811520679059988991129328650351229424497946463878055475802792091367644016168578389985419967914430270763153466879262744965151732171152388189736917054714001877015855159504227384145940283049397661771117357357313173276230808899567568982282865640813493378904214325894361631166081638498783996767389667260234617844011495164923601042404471542710231200782237362236690396412115200775175470407399789337872462512203001082284645482936982157599721014206150266875942499119286777748806309418773017525076215374772147472018562688931158881755016898907940253520023810818466347453568472927323690038922234461593581497725367173963209005491551881638269282467455236732440532104488801120478574862207254740074261786415211383641369280435467239263031024076756741849024668298981823043130939624359721824588498040040519290280893582965159175817246194337113603997671646830259326359547204932182260165578053773405949403277545322046634851655822248043236523934056702857137349072229341868163695190565793959918143406226679446512949639189245980069050357343809675333049425801699875835932601839950887129057)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629064436225580396216869962495045439000633392069079899314742,20284826335851861729320266833140280,37634654943364911503929,30506001937269170547213320898517565,6302382013201020671068085589748865832458624716805519055422,2228525421439308221874971777599,227305210955804592599898689,247857539806734889492552259,418003357400470201887488694569256867130282877471181052204834134635,2386996253282290156061313079917,227305210955813388692920943,19148456740462739556785849406528114,769328626545419318911904780041654273720013167202278005,2436495720228595432264582240886,2782985929463230250751132703351,37488324131611509561983,232137076789023220387846786,23319422840687685048964,307103759657210868664343175,93911516557543508639285993648105619351526398368393,4594082886394813066,275660471844029208750070413,37340443892473248225934,35126834603619243170447,769333376336559466216982379861622290977519425719507600,31436639006588096060051,33208084958790971988630,37634745028553745963671,295004614078322860752018072,6302361059651600215761796538290221022166307556432280951449,297430878387744801109088922,276871021877967608932833947,1911609144309626105837728668316,272041074776381591135361693,272040041236183747312163486,297424236767143568129858207,259946208121428378947197603,279289021235282238562310820,291384329711228145885452967,1881896165367509754192568359592,2545476756089449403287930673833,769323145022048072258580779507993852991080370602908330,3050430545678742395942117087915,6302295197078574239048476144866660787561308966624085547694,3783298311641415384663353432751,2990941722028486155076035451569,93911516731768745441362547139269327547601863973554,29856964834787577992600495460948659,10304702164990592434862950156376756,10304702164991478743359784409111221,33832327020622881016240913838643894,20608176124192823071773857920719543,10385831800987052239343518724266680,10385831800987052239343518724790969,6302295204385993217275019475280412896511099298824139971258,422945898512411314405078588689469655290068567585783978608987347643,15254224202714187119042071851080387,83086648750910034172654521025814076100,84416120135610193864954839932163857093,84416120006802767036113277992681085638,252580904514281318110729845164036496071,233350430457805281005214417,305890702577699229794441938,37045548195469024041684,276871612173775768615230166,3464771153100296464553513150950672254951726554156097478208706235996889,2505862675570295097027421444829,1881890118967272017599482239710,279289906552890390252821215,37488323869906533653219,37488251812312495725284,461847149182795861154798310,422944692695802064967867938230793927542218256447307463656826346215,6302307179566684499518778937767933956997903145730202540776,307104350925728376260303594,2228535090779487476296339364587,10304702164991035156725125017770732,51629088920237832093025275513695408186756238760354370660211440,6302382013201020692851476986478596855841886496665005071091,6302382013201020709183036756689965728274511942799458704116,1862074615858022673997233527542,20852842739851526349883797656509181,422942483155913386451500613258554109456520343559005554121723222782,122303824079266041312295784276396481281,265991427046897935565855491,34536502762275232357124,307088411101351443051354887,28337333719248204765962,2505892903733876423708277283595,1822460533715320677875035839246,2337464144601003531920529038095,769326068293089568129974595504455449673531763885218576,15659882301934459951446084327217937,3783299521305050719057461844755,51629088887309834293158579405394611064230631444692121976970012,1911606725719918924455430036254,36601583168240442186529,769333376202733214293425810320118590659334040794307363,308308849382854663074552612,232140323776226381211769638,227304768017760847317998375,1377619888536661486943304438776711018978091,3733781917667456036819493722924,422944692965572178783356492633566507362934997790827260807478647597,295005647258153567937764142,2179022328010241592019038903087,37634727007558166059824,25962752096817538851017276697385777,769326433668428122123384591226472467901560263804328757,36601799402618561010490,32322569069099636366139,769333376336537663552266449453635580008314478167202632,17039446328262478808135854632372276755880876879,769333375801118330961375683000251043305932564687362907,51629138010981338434559665141249728790399043891774879243311973,422939871072433820015113529463922750128485495167466120185266969453,51629088887298141120393950628309594535155798798198288736983923,51629113491048663800487566605478852715947161369482953825328042,769323143639396422772381822864012699477806508903111595,3424283503824651893862308768601116690463464183421416263311093901794237,15603942085788219107177227437180624393590873555170143925009528486586673082269487864771,3424321357661598792968600755717200898572291440262369596840655342541770,2238259303095131032738199892232305605087307216818657813965782863856772052121787346,2047303560868891409645643513775436011084757,170826325733032704360378363814039100375,1425324181699754164508878178540678421788358658832475655157301467173221935989140492000829004120949814601119556443673783842774390741993,38633489346172381511803708442660152396481486352264951405504991162328904789937808159350565716221625749289687194622,4660944706732041285103607417094668619596267427474039050096156204217494138110553246703355124223646806436092927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1059515919984380012555046867841217017787706879075411780405693457776980008212765344567980374771535958147515365155900615349333518934746770999356215783886605247679727243505381348236578833233237343570939223627820103500704054008004123953190486630405458175283088238068626626632581561604894630235490454467335143561281995475609799463304549527207040441650689473919622945365133982996479704650925726845926655100933478490674166528526060109189449163454924924193491975189063535817758221112483721682983138739691010275645429494390321210085001991944450604699035427232178760752704587675863615220288126109839566681828510009566982801684460237366274460715804578692460990804250672829999482900577489840790521458379467897648592707228954563219945046371987706976287272168710435418663854269038038717611279889634182179463547672784381111877834044444207005164770079180016257938647785091399313166058438234864558577706395490402759070743854122561377185666152950773391821383554231846215972269032013813484610120981684186100026136226688553589374555631768718756003935069571618715471070018911611163885898760729985372512108458070983424549166893749896009721364241806423049954932151785257959249734739967515869057988211006359127469874166772132165122315892664476099495447666102920750334180585474891373352891827800297390577948128154797923953958583287782209610053534885497888575757155616851429701805517645359072813628005957791192468427692420121586719357308694656336727306982817508065670856689629439715698081093837044344758085858986174110682455700759310854409458571068305308522523583710979039885848020937736852186322336581476198278892955731091243958179036511764815615778027719051648384139923236435906538417478694648213654294139195763804962521182168048527707311765106780986286644983209519771750499404907861295732585225406756202881244801100707992934386991522566349162846195477760833693342483775234257221646917673595966366237452101201876658950117818048380282694604124279446459025118875591048026371027584051102089394035420455202836315806980322036367175415524467197563044313539309792910207420941666882789649595666312977655449863845300553215016337872276024373680994225876726102561156279491012510336226761451618421934336470708986230188431036502661173150330342520485037284475618975313290363196909708650748162173318826215986699695265569513220849420724134725941249385270891667528905081729832640376213819952555270549409105225424618680231921108195049885605264900893645895719161121424775336955316036946493323382995623011774071606107381051124839882846044805227132836757982320002727011503626342683298095209309882200433625896439243540896078286575440726397456468490881997454232368943882767521863594422573513344810576437398585785286303084776912745511879842888181226830388536704604375706398930822600902500026725136063337749400809277508446314359284585562501351396678298923277843823408278578486092816531941667438295746694511691012730881394793220609573155012154676155705314825351621573166382480641622647500562807125307495808582552693321614274350097508039726689247738614911295780374847443068445785842219178866800064985070037306602478966559028895460247376517337995637197909727098559644287860037896810201031677636459189227060080141236602305640826032529192987874899428826933283334891754545849391109266909237831314727145126978817198380080044657444802688998985788225360928843772411565809670899671571875517123521112466288046445422579389)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93912765600722452509933555053741582406213816425663,22433835009961551175006,37487243104964090764645,93912765660636739887110010152656755793814133022154,275666374730075200696229323,24502408684908899884795727566806490,93912765600722452509933555053741582364430227086827,3424321357058678207434410686155710123065182376133428883470107173985776,1882540574995313388911771520087843842121900308496982071159095511967417732835581439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 365557292639772711606696716447086314741986635622915585294398229090025859560096897245301264611098603601708313399973245423725917571198315277578507557571199727951592184694284748971138917774197437528724100086640177186716901848527794048079800525956343918583142420920609429297954958234536132086342173209173084492854989323699556690498510633460875565468214850640813904886699760967175294180142821147974487930198268628168415379440800032372380885889055059217532946988594860351978703435017095732039243138498832285127786084462110103757106321598622966517223142394168323582717739767922196020430270553363550324779279087290376174652066592002982847651892273165657663843553834607758042376427913707083603711100707118597629407897272616496152093489254303719629287713858103609121574695332563737046225094545496614706589506200209940180579082296507832607659879574722056532739185463559987441610112279583633286215831001507232008277731125213021502286240901189685817458455483433117079594387570596767184706374347385631856530165467650400470912942945916765576525440178106053184443662064022505256084070214159402663866506886436762278153165023983013763240800115628529434429049509230357429092875408957550023188133465635494367312453734434125034044547441919414648267139249222478889265225283375819616476161704367103402084546652478679057520972056231368846515570287133171371203623057632799827998499875676037727719326068481041206116322237126283902722065705674153676933666044500687140233377310178184475795673207447848449763459923444405136222942308311317398128460725655212161851703741919328161802617563036609323401512488419397312301287909323353291713430530646559184012840159195010220099183173366689641975537433106209446180553396540991242145451986504554565677788201766266257869290018411761450278381226951611250514388111997369962132211793405637513866820627805468352574631514567400468459875529355501191853365035000738655113756630917684643764149161354254161413258815668351969905649437281475441492294869120562790042309375573513637653131201784134577594931624193750635212474076174246307230594475087269895599780827372297720264696477427770611175002826868084630299522218078845358139384919119406741913797978347036029162838560505479177914435700050744958548611536731410652757710229503821325679778708254168149537408812159784255351181800925732978618830857406564430656570105735281117163535728890343493521507708915979659601426461601886897462721824688039149215367734982363817831018267356199960317069855004731855401683174910352580467630422212699417646174883471686783028762252512923430967890794824996811550112899379743963059212994081449000116957364030956223585367016777948214299890640165816432764379941399510735872056816295300054404305708250021873340138095012232167737102375052514997111488731013138469402508409162451300982122596692124821246839986614029)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11463960644619440003653998419646189253468495411,2416686261453242200228716781108,2832519253416520878227651763766,5709682301697571530745411503067556399972752952,696982702843971547809843369277776825294395,769323143639396422772544082138424356385920397121822323,297422760703314519340654389,6302379014563876409942693264357731316040701648087553548132,227305653569578170133159781,93912587211119008676244754543008112775754421772134,279289021235262444668559208,93912854803703246632426121196614672999659840348026,276871759909884336914472827,15254224189412165279558572605546368,301050276284162521898819472,301050276356224514788040643,2238421687165529787589800861638,16633437962909297283839195769577417,93911516557543508639226572526219578690616993095626,6302385006356373897511411227294091341257170799764295786445,769323143639396422772544082134790788867758980250050512,51628990864466996439304123320646976428951963250163474921529329,1904773562742534353725649949341733354872273530879272755558012411584978528978182143]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4069132146234228925966070712196997349656475179727331349533497454326457973304293854864640139447332269733657637219073551362249891905748851339384627419095674448935396228393417474956689819027292895834198318775354878723606104085934344942558660593385570633987199561208329596175363658527603859524860794296533907850276363905238500472769554915137214303266841276230227502184257394959594551333532023909246586875492880201466890178589316405394699784023311279078079488973910734506397026637529304262511512187714952662304535517866477889289006051178335579078467024317852908794784141749944325693290808767358401965595181613018930570269879690699434939479788013855120022274071770873148914110387944067446727993064388427790711949404683265332821086378968890097930473781418844423714531465360535868468939070011163026667982104481646203696041462168448124724776055453853951628494560372268319806688923123811139967299841345438685261935950782821607246290453840874068691266765488207731208993314616586277279097299798667270177682457423483122801013833246850097585979621873461226854403772758011711043313430442240814903241297975867368260250813448410606999233758853288002013049701495150033119250309602723838289566963144170625315109951448186663779202377962293637415220489280189344614384911020602404335706780595787286495464442707019577005674259626102152297212511727482998354913936745323674029091982935935131139349936900978256898056095870835066185997046433820013065574026613732005611658549051738387409089796403600637754454590946274301550337089017467128652457836179511541300790126852113700862420034388872489947979262169370222101264825925814005465247179647541758410821612500777094867005109382638528150325341856117131115916799171922394577041789674640598452780153305733373768101601633580935189846270505378259862865993272553838207416679116578025849309855904242809581650204835099358874346061193667437501865609955388389007061506748984919426016773873560918717199906777388843560368932349675905738333352824026443860129853076095194451966457030063985143464621969756800686969038153262823100965118293193580887596766311970461060652253708557426791872276977489223777937800097263453623751200820368280337890348423283690545067896580435782809042340550857603105527136304675014772548498419802293403217656431226745997354322852450188034280447853087288084819760037450429181295387025904152900200824459433932937994144384663031246046279332153106192778688559217294883839312454027160648121517544193053485704665896132131872786932072843798216485905563071967657168544683032387537113341714492955491096167781093237633535839900380630024576030476693966127409562959330029264547737218276367488212680006806722459530055596277818281946191749563050476384556141090388179403311775819689908726695804061608445406006051713195395626509681991837900659867424788767319364607685674225967284535855526077883666003806320762045248595246440251946425548925554258000931713116529439320881706209614638540625219635274348481)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [296214573077765996479422476,227305210955813391914639446,227304768089831635495460951,302264220266753909519622232,264782501767785637936537689,257528946850100063522168923,422944090290227832382254871346786940516360173587237787504666353756,297424236767145775206178909,2228539928253725423486414692448,6302331125540261369467738279838163178233580766930400583777,291384329783294536016404580,1862055270388235384555915583589,302259202175839142352953446,89890692171015211837090724381054326789811535913077,2773169452988929417928004313209,1812555803146926324958976581754,295010370147117773816504445,3464723427842722964211285499150541629520548375813808379351205404614784,84415795567535306647334745246839349379,3464723423021884299527923614100055889706900767293745514757752948400260,9637101284108348537780058326165829832266151756431049760901,10004900213916161863786061612681904045485243144591770001544,9539021569492931650845124116428210053665146451447954940043,9637101284108348537780058326165829841416745755267705479308,45169180348124061597852531865281493635281760120292798074741593203162685582,3464723423021884299527923614100058548487410895619621327613546228490384,82161009807933571772578161992632803259880297267824346779558033,3464723423021884299527923614100058549461085410932949371727240205901974,28383014281395276181732750247332138620350690260465750690846876625419837592,56377825827973983314073,422941679686891256956362804157241806844402264360049056491879538842,295005647258153567938289819,3525799527258447132141183705244,2337458097758224101338476224670,308312980876996044913451167,28383014281395276181732750247064529671986715662193262327837885213589053602,302259202175828145889714343,2139382853850607218198875578536,2228553225847157128277437030569,6302367048885131401282241616280004549328407094153992085684,1822460534305670535827316449461,31732093114755835895992,6841829417568967260134433348643665881345571597568159391929,422939870974351110782217238049323066048716283310372254617834758331,162184315222353895374032518914072780990,2525669716493504679048043241667,3464723423021884299527923614100058548974337295842840888890751624028357,2179031998088632935745348804806,295010370093037186571706567,769324972166861586568217059321700444195192465620607176,22068687852423998955517712561217737,301050276284162520556806353,769331914522689919143806629933168087023338645978751187,1862055270388235380157869072596,85080734133499023252970383310095786199,51629137969073143868867184248331967960437905675857060607434969,51628672060497167106188130278343804085562698467505502669906138,37193103907133142900961,3763492480381408787072150282466,769334107221160800194909300060875820300936161174888732,51628402224535395838306282253220722940614924094126855927767325,51628672060497167061450526269575527315659781970122503255105822,2060145021258005562479679283487,10304702155319186526508251350573347,422942081593164555536043083462090818295197271631839546732319220007,36749301304219057398056,307092691520710050530140458,307092691520710045159006507,6302367045962306723140149500583295828061556108913418838318,295005647258153567938289967,422944693210810377437840303270055359591239702776437906209114562866,11463808173528260331936837466615663984798736704,31436548886215157981506,2297893588806168727228369772867,769323143639396422772544082144468690137870590035763527,2436495720818981314615835304267,276872350007501119050228045,37635303532075701674320,769326433668520698865688192530484498712633992721867089,2282726176698970034291912011181281453732406303407598457253550680957084288256516434,35126762546024131371347,233350430457805281004986708,31731696813386354172245,37340155633507915407702,27747164064665387049303,28485069849815329579352,33208012896797813875033,287751354254497071139168602,227303882646116099047170395,2030448970081701328593651605852,259946060457416992473522526,1257898213499882300444222693727,769334107221237048035898671647821806499348748764062048,3169280050826692272139925954913,10142413177600879592782470374498658,10304702149267915897954249730957667,5513815960464362988019107893711119828282097725946588010889344354296164,10142403264407387126731452154257766,84415389889574636852173257515528233319,83086648671663730686843616574586757480,83086648671663730686843616574586233193,232515972681006812130024349150820538463671988107228434304338486422644330996074,276871759963927531099922796,6302367045962395947923605905107213997802626350536059134318,93911516628322905897397254246403446905936513737072,51629064436225579325775653255805952312403775859428492451815794,249913362864852796526000706704977437044,232513652993190102480754690026510790259590811368104703256710019149967757877624,307094462660351496502124922,2268149173217337386396398952827,37192960029470453768575,2466273990020326973540907393408,3644784427818549221708360327553,51628696568450640759749467113995286165386372904642817346118019,13470880679266367778733855908855084480144548228,37488251812315718525318,307095494650952598994854279,769326433668428122123384591230099245360404151328448904,307103759981399656179081610,6302367041942775741732378475486429909161855739949785424267,110348280337824833009084591246181799307020939501966,5709671415985387303434368606771769558005457298,3179097725453571856390997418387,286548627387671304760992148,696982703330828668123036808334367241249174,6302385000873467874613942719690410601493572365909627380123,276871759891869938404860316,696982703249649508479343382827343434719647,2297839180797813478421978194337,3723878398533872721526152503715,295011107998866309462499748,769327529794732354184668669753451978981192539533877669,232139142824168157881967015,6302382013201020709179710684893973740799302606932587979176,295005647204103772118819241,259947093583189105867465130,2456305175609279303395256869291,295005647258153567938290092,2416686262338794028548527792557,166168915966501173867060172761350676910,2416686262338794028548527595952,33797804220431612354994,51628868219926397939869443342960784063076016198939111541055923,422944492049258826149677808769328083971986870408184740120379138486,422939871072433820015113562131029974528668422708047318288338133431,210378477620868030871773624,15416493386689754300513593473180091,37487243005999187534270,3525891407391751382429267534288,3464762923769483846448613946897378168918318983739692223732362757153233,2139382855178826843498389610963,3464731657977078140287495462194554435482156628482045511054304459760091,93911516557543508639186946355704971085612762669554,307103759981456849305903603,3464741531808504159714453373088478832879513747623106439301038383440382,422944693210810376706866417262922016172812359681639004774883271167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 199988857697453614979596806810728116475944069479000660903989821800873141354041127211256370376576481394969402055497493242773182743718799021235005568735018746241060900165702710586519889594864526756868179711242659695848411654810410212736412313472858742412557765932752817647347140450154014896169667652513757476878653170781253698081883662496107066612399815473590884850483005201120807190862161274687019437733626374873430541175131461796683260429986335403137999073092840237172687960640570297585647098190174825091216092860856445812315845392701107844229489001310751119906041882737258815943900771092616605308675816750453042784887162441961466633702883033257240919853181222294281502057232486797336595260274732962751336359380748513138547586501954744512304020000263859646466720645470948021936550548804813896592622721770669465127902474416727450555849504832550226811650839766658814162262179636294844658834086002812948367000194542962729460336275040193968612224711839153700539656491902727267417856493553945611764402529123881320950642147379022835482331315015360143742017102959227356716932812670983152565149422080269640943338061959074214804215075905590083076640707824728704478079772246622667014551051445302846407568844432561309950242943905166193992594324219989725217982128744382761407679087355586414334695378872189514550761314813411037056744136114889385605234827243794850411403960369631546042708734955323055556117820364298912445353345168440394919893232080035233497461933848469263320218012582590922050456304296489690647733584391994480436865312316262081168793527562398003474942922369312195540544750151204637144579976025509027491319660620262393414800291045605570442847791921901888319353896339583154340090987816651857388116262700964093996561297827125962604101406094468586545183462792780466694960734300809524897399885546942166822095840181464050704727784995650238098548593514434899473995332858449979760898242135044204629331942123262166368523240433469993310749705101468495588754585179748708063002598772291613577182378820956973586987461088912159190673647447314291266736620890818272099946618120988149184798756035970061165024152405702314757244105815589670062135174207337170142033629293731612680793250228861352283512809919542360700957191114650646456771414633635340038578696013536451971635636213526143357708954224681255858499132514087072568961967605226973683460203610827225445941062199948879769240241756028691573198812738231526358804489852910313076887249971389741702585774698990727916050009647643777333809905699673192258041621618488841095293237233150755992229675139596401565466853886650183538911320129645754585741057120316337144849802779016336917569100041862756650334227315379324718385562320156543063262531595486156315903197185939065512847703209444037828500585049193560983820558956335437882327759145495617663731281317225397994449737724222221324031957940295999328929740791382682561490677777953107619238840865052726510982851657033971867892323288428386594516662881376502471475791684559241163437854640651046553142526537601241956763793220046606472123022047939519441277546952998225847364988765496699524329199854331963371189826739822185252873717766577238077517503403918991346463227975923538931857846241712510777435782651205444433567260429071234008426776142331687721785919800524250954253400021995287104284397488693679586943919515175873147608773761494613844767049327467089457752419773652053880259936622499975487455850555877745350773408117074763262122681636586161594357916216867571424093670347090533365223444886375804859061468759027456167442448013436486543367884854402975598777526999983030797147275522367512506100792660604882788059541631143837)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [307095495623939045312995844,1881894954818214500703236727302,51628402320316367142424339223687371886818364954028769719755276,307103759765284067192119823,11463808173528260331932000287561554002261189155,295005647258153567938290213,3783299521305122776650426032680,422941278050570663438755392259146272487619898868991663343813173802,422943688457640049098696133821238609894787758176904457218824741419,769323143862409321935069604821754104751541758666875441,6302295192693935495350022096949207314623770792947589063218,308304126439840662987022899,3819448341754454581,3724005336778148101696511550006,2495919259523102728636450873912,1881880445346907620351983723065,302259497341767516307956282,3464772801015604131149925429155735671925999602162509310818805762269882,11240904201946239534567874542024647284098212546,769334106551936996412834745220123663722123763129918149,189001529928558441981566173638987516304826164052378482218309345354887655943187124906566351,2466253435476623642149627142866,19797890041791246993900453969011411,2466271569954772120498770584276,769323143639396422772219454642408905820233128454595287,28383391822681349308159662680618354160256090008542187853923571624366580548,769327530196183888687911001903413620807431680804922181,1822468994867730253194719404870,279290349526967332749222727,2287946543324916370087401497421,308311358410196488516510542,211586961295182409473631055,15416493386690197022371360354739034,3723878399419406447471489753947,301050276356220110299243379,2505885652245102110209297261428,227305653569562776970372000,769333375801254444573082673881465223035078885114258371,6302379014562761367235590244204888934177545234165737595847,6302376021407408113546413032861880724484320056860977931209,6302307178834283278695353966491530135328300289340386714572,276869398456391706250453965,422940876217908038846371228111529794379439561898306490420881138638,769334106551936996412834864074458464274185931988411344,8578361954808348175472544933368985411913115202589103962753539448419971142050039500543960474756092,6130697612004739165174749074653348357532991310915885736959]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1091230039985177271284169372735163171498274565277555849774013706588329961581139140360650161915517129254763885641850690176540490991011761608995074538103459265660754706585080321935374421596043092562618130107061227754501545617611778055261573666546755616935988777126219013525035470839470821323628912842139791086153024009332667221870034695568520610971749576314304393803395389153601855868905770531612443397143281445495394095195519371548149398896771204617295986034194345434207427927410611487607383662665655074690722852714846930221880123818422613708643103812605593162254116777178182105224269336028653876741360357044082106053426801554366617784807047526678555019757995861022209268969801850793649054463352483851920653506515246482886716802775809827285647712042705112179418220195098594932663835281105423825489991291493127355991448195841248312665620686049207351547982095209273508374482696125621551579911026971258859429110409034045686963430069212298021387175484883198382680310717905473385278895376955663068583856932786748871128204724692743025546063284225980311071756556506358603681250705146445028136168236999697177876602771051190778118945752039202708863701162050934310901621647996039151903696669700527159635094296767044933239045058702559836926120900509650347165102867311455782813654832635858887809108927980178663847492462166286173073551166800288833658150093497584967587651448482070065984694190994372513453927457405669953567314599167360972404900452380616742754318172581110490258477798364465337115378187076232964060364477434726804979005798945843496180310331162352748967064534447532472006170528929666870522125458456998500355492531424257867152930475913083323600615709765508475691380588413538314559632038963607327827293611953668747112286534025725655028081000413807684283440681796572257324107652431137339143202546930083934590025491622284778214576646489138537170914254825157546039536145586692064574559095423998243470747755044574515537219687871109631911506537088225996717089588768462176436188960131081274510255062953036213045084885280059094150481391718264533251809649497192063609609121588968047313748670262832527624013117022771113224836799740095335571935461266545867100202458207036352377646640623282049270911218147951957561045157635409057803317491453630401656173299942219516072479216710213572596398065846048152144210189150729699613388566628115732752662843208521632884767464020696594545915297096344416944914747265652430763296036240464979380231571741547567791979019385981802389851342196205401468181145445925573596423364343182169926854396354665968100888469379163081933763859236413382868102626109938469687531358962763412046431239176071644683950815806994354721676578231183810143963003941126400463500368288989023960598244419010511802352788761361597404973710002620130013589060789213901465504340822833950015743901658417871579405253005180353797744295583251533877271339902955305202862446190293936940781952338476933409146975263899141437279903915100576744205617349322394249587692945300051265958265571325717080213160)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93912854803703246632426119987688853343230701610091,7761595871243319678591300346493684128935191671,6302295192693935495352016506850328198661686857519064163448,28383337896205997047350395755144192634672751148872463135379537909977064647,93912587194760864264948421559069581562892629845245,276872497851709278186153215,51629088956154233358408795754903792763285452617467514404087052,10304662507381364878620179015968015,84415795567535306352132763886609212689,769323143639396423437969435850658830927877067181925859,903974209010588070967430214778590519933714138139239909,2228525421439308221873092339174,3138931044100527162675701683370857129248261284851645720051,15603927256258281951798125549528115528086346957170565583854836117435135538419404776959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16976067653526464540814594769386103078696957828243948461314168680333661189977625987454033999096263321994746177169305994416386678989514360426030759936271544561377494689776125716615976340599590320874519039856244748474261551303485304469650023936934433449754374121962708322516132045661062507572201020164322322629191358444159567155758430961391380200626406325169474596289745445743043662357722734939417217831029865858546517217993347874475122451808019439964404686881951576805441154879609833169434228953678660868666065558539080165499215457504968202629863742517035292974869750803501541463165647206163356514394701788396468993484373438639215074992188862799504999013557455820693118467264184509333487472128592745832193688826569189011115341298632187574226492939324825535292706475255722937603767365488543490449884252116387582751077446670301275494877728828726913486965897725720740189709479292929839862925518238548265751915769956346755658288730859481510498552466765864185709139358114621295803291664059148535491508859748940012790815325712095302264577587603631967557565732605102880065787178384624851363401770660555661558160867009324596201748803983619518524967382931317938480776495057966587941769417478045790240025417948383475577604784654276015184982315167482117089182201136389690640479179090670653734190547528015848607861511414383998148937010984786788661233870070573916921505693717723873466936051828411519671731100781287809140982084450573128247313549069494699482023901711786986031650230868435401927437590875858814214558497510962984369001778572869840107272062052049391386740118913898615313100080562169767422366025541741950630450035370227299888311456576242117475399070679474366066130028844767099598339745171729723829615009316206887087712114236248350111594202781920897378683403741103605721578884964251358812514254594433029864074129972856155771951282648462964436917463101658353320167463157496822092716572787264926705733766216251207049331378468411507730228531690188292260383836323470407764507929082077082621031020077187666879599815314722944658531144457605489807584421004327560657969551876212147763922195590971952187698881640546065759021187886717454823140275108381489712660773009463908068071204927323182030370454822080869240972575504447398332797403438963751620789349447789273000767883461440216077756038614694627385882320651494837937545666507517634586420934677625239609624738507204131593754331105228196931791721242167744040578579495914669399612710869849669528842298300089335982987303812864395994125348374641003486954116102289112489852195277269116942676319368785703445117466514543591564583373018113806883724480295859207840603014809715167900715796535114836457342296499677706350250074223351016906812669847591830490791082292459119079479887226062005082407065794441975282683181850244831292408084704109049241021471339378107276701946551919053248)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15603727116863187513527029110351275005835969461369598499129585941091281585570178082463,11463808173528260331935628540759923783059646291,2179031998089119331102979893076,226096285172231957805475671,422944692695724242563174123059118254592563440822021227634788542300,6302385006355749275196696986098694719757695165535373109093,304682955638128525574448998,128285755817447095922408463384044513132,37488323869908682712945,11463960644619440003653997829134109337103640439,85080895838114635156693484116245718909,769323143639396422772219494256495033307194938544596862,37634745028553745442701,11463960644619440003653997829134109337103640462,6302295192693935495350021690865162412520458318115850397584,51628402218548719622585103971029167061796974029465235297150871,51629137927155448828837414771045924244735959897718165030021101,10304662544862787743228544013281264,11463808173528260331932000287561553998771398641,200723731946773708741708341159437510646,28383014281395276181744727254588153639147372243403626584833475826738767871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 333870342577587145464735526957155363470085721420609400540153507049855763356492297827266223206891980732314908999328555760889539779916084830395005059129121398733496087549494648115796531283123100572165071793310656023297833849264673104655226954783368240767284470704342873430864319645496356328255985372259317828385867553723361583832954035612137691238277463686603710458321656238522453485948992765489648937512320399375078174605697790273179971103446176375101916008268870712755879552320340098014533115515432296918802611602507887646040104471173822924078070438058066627123335734549864820832592485297936168233381644546322611339168584670817609417141278910568355366496613707010414519334815113977568909507532862109436223140936823111464093472140943941269706116390604857031646536032497259429178395682592724656386440860981780369994102218778852641737984079855805118510464980069082768613688437682261223524793756809632704845562134385109597390527425602397456089504872155256261921944162101480961410678671629133072004324168426797240699603848672698437934465679016135950241738800477877707501510797619616080768271024783887915521559297868909204124552214126637685896824312471531708393015248471083973316538516660036648240344633251359711669383339209862343052053836253442118024544891207740862660849446102236107899241964920473121192502056529739771617245583683918511769908697369257846606149236650160259117391260583736030064573971928207651315170294248403444203839699221162497825513523339190361894539939110380872099553880415859639913201412658083256402383393873659738252966644096696079309668181908113781046085040984497090287381325648161805157835969944367942433299404784214235261692657653063892687591342403515621084571907272327445910630422961024773691547484390385890872725326360464301090810461283481613638175832898321126771854436766031782401097418987806676709309668501349816635862205028979629733389363560925036104485956351518290852473627430209047345877300379728775604813218764327139867835602247683021135002906053328657277437228456470788842639491833334738392553780529440729236693178017178867392108157766784969420654716673327905405728838492141141863468041187522416959155740095055179404424973106336531215074514822108438300247679034240302984127405575503915310395349339466805392985519643138051423979979932387743404403563140996831073140883340149654248201685049011116412058358379609189360576811964588129668081530889780223640865163486929364151606534862290411408994539699579452535888672278159902547892419877586571203819970830331966763386217949034745456143885731661792392918872177210019466722356472834216380613933864429670980346297353566811801361942911922503022282316202332340501863298807560446941243062776519799706341113553170087614493979658871762499918103885743423358727263898095463197136985529039039594549375972727491151540573214110513931719958477582905158220533474235823269532877193789)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [16771162297569020027418616557773287077579597927,126291913823769722112944677404126488684,383170293469302632159964874336723370335976546242177133,93912854803703246632426116359140056708304323487909,11463808173528260331932000287561553998771398822,93912364187308878958717017082219231610940142397646,11463808173528260331931999991620863551321909499,51628402218548719577929165072190571262388769029331603313535230,2327554577443941059139283233026,769323143639396422772219494256495033307194947941050630,11463960644619440003653997829134109337103640839,93912230382837687774978160614945190112912423135544,6302343096698745335864634265673622262635065753723121051968,93911516557543508639186943932539948912415402633721,20608195903425058517593001971984893,93912854803703246632426123614466312187118225730046,769327529973176428062622797886103264206140582749547007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 88490015353873126905023733018613168635886068382681307772555404349742674429535634703569118397000168263424961045227398409392247978292581383653388795601769620374043418204568650066711259729310801468246694738718980711047062331960718538400081400021446763018612218756196862624368425798576105355219408839939361798154565595234243737789829511711825394120234768878058482248217405791153950972635068651755524966029345744915530919263301685274674491012659713566138486199515675495209465911203191569830043688870818959977967093558652276825128621145230416666812512921914630596393109966230520227968852074947666619833772354319281133726876282788843284466408466203744396696298309372493211047916191419927511467548388235218314138219365197665293078801372709546536880624778613937649492509487604093004729700211037880230051311331428955886626159666051391136823217844057671300000768187870372349773105629331651173512035584071983428518532604972680904584856079856432864380796412392590608633068360783516466899368227585865109227404110985950970682393117793494277980601893038147354259863596091609068837353136834769706112791595028576492314921675568192294118112630254549077308329908174845962376737776609974661159456099017232307562477564496250755129948420922458676379986517448854105664400380538877104316067123300868228288025405384885563787513258927920175690203208220404414984799259793045455156105458767407510211729613171513115833153382407881247147386207104488871543074513205474962300743559920545985539601853694924923486137374035854514915391734889927035735618455803896254331554359116285231849709963898898120334272529843284801291816008340547554921765448104477275822216532715704363455650992694361867372390619152422674217217574284803817632920507630338678322852012517099288962548580533799379983960834288031737153558044828727515897690728852696521644567565791367715873519767360829776669878883625075323763929857510608265509448881902582286178854994624979355200550335342412198661340589107809359783108773598776871852779630898126140067919866260777520423687684665426019182207457252490135541229457393208546188522046515136198049723257563265442860054110139528943189428437622242685999794602025368688367951656770539119307276641918076143785998680202092260819402037710261604026636465442797338659739747949608514990038139111345808589810453746371469586771864367568923075443081221769708044136106341634029590673590525975076304876522646196366837949815109802122992239303153035398223989289916892990666429052958514580363087545079605081991322556237847627637384415426547913069099767683055864097871159377021956150259239603646443881836870655412262257584620806951935558040198846816544501166383636082173041251616918191694799512001691993416332053154103996327836498558366348145188896598311697718556253651952329192040750916591292462905652782144337827345827081396295709982926186450797475186406231034352206145651609295563650316986519192374043306506350903300)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [769324606791294345543866540119418440679903922197113344,93911516557543508639305800689915227416602785098241,769323143639396422773193119251785543357249719306037762,6302328130921756054519589172258013917084310990272804956675,6302328130921756054519589659045753970701106193254298429956,6302328130921756054519589659045753969667782280351902345733,769326799043761231598923851941536257508984328503437830,6302295192693935495354675044090425843387142752539942070791,51628672048511025598624478486902816527983462421679706085796360,769327529794569007349702907877421058048814054345288201,93911516557543508639266186607477287454306488035850,769323143639396422773193119251786429233310821592082955,93911516557543508639186953610145404546516417522188,93911695164952923040022756502970920974186160859661,93912230382837687774978163032206317262254407690766,93911516557543508639266193862803308745939767011855,93911962773895305407500457350032127794141287688720,769323143639396422772868620510003448619124666446129681,769323143862409321934988415769472643028718466863737362,769327529794569007349702848453880730415521242132261395,769327530240807161808753173495352268490867156790290964,769334106551936996412834834367524298883903221933550101,93911516584766762931517140595973793509620892051990,93911516650100977380337315907763985558034722335255,93911516557543508639186943935491788326945911220760,93911516557543508639246381986471464203024682199577,93911516557543508639206765486477249089431502334490,769323143639396422772706361233175120987679002646030875,769326799043750341898243786227964071341219827993029148,93911516557543508639186943936082228252492692728349,769323143639396422772219444724385614204859842611653151,11463960644619440003653997829134109337103641120,93911516557543508639186953609259528485414131477025,769323143639396422772706341420088977573561145666841122,6302367043404500250401654992891034805247605645743742003748,93912587194760864264948432439401958094555202202149,6302328130921756054519590064753367165472638972804805700134,6302322144612476800281119551257877198502041009666787650087,51628402314330787231358900108370615923388563546547331074894376,9637101284108348537780058326165829832266259878009699969579,769323143639396422772219444734057611219716821300292140,6302334117232551770325913638514966670742581617127224257069,51628623008655179436441615043477104216299705970096714353486383,82161009807933571772578161992632803259880297267830948949994032,769323145022048072258580739883031820598315571307883057,5513815960464362988019107893711119828282097725946588010889348381452850,769327895616216494534482724416560447561622070773426739,6302295192693935495356004190916949800472791549239702596148,93911516557543508639305800689915227416602785098293,6302295204385993217275019150722235484092499767347039709750,769326799043750341898243815936105391609642895577197112,6302307178835041509479281226840858513895579653648453741113,769323143639396422772219523967051105639291184081021498,6302295204385993217275019150672717883406492243092114254395,769323143639396422772706341418880051753946516492134972,769324606791294345543866540119417259926153618200472125,6302328130921979067418751859901313911313700852173783706174,769323143639396423437969495268152167847509734471248447,6302307178834283278696019473034303114778319938660615858752,6302295198905362077284134181123031569467357065676814821953,6302298199368223517627825253278089615682113377107132557890,93912408788799276019963292900100859219888106121796,93912631796251261326194708257283585703503165925957,769323144397627206699723291920031709072247840197323334,769328991296206338252621032317162756547813178411854407,6302331125540261369467738279838158340759378756163066931784,93911516557543508639305800688734563738291335866953,769327164419159674623973277719586112872815284364520010,769323143639396422772219523967055975813913824025913931,6302382007718114620924765751726426207221717366399925758540,6302382007718114620924765751726426210173430739514495871565,769323143639396422772219523967055975813913824025913935,51628500409011910165332946375714981709166292738272756277455440,51628696568450640759749467113995246536793283426491598141401681,769326433668428122123384591225262656530046929968835155,769334106551936996412834834367524298883903221933550164,769323143639396423437969495268152168117725712113478229,769326799043750341898243726798377933802060370381384278,93912230382837687774978160614354678032996058278487,6302343096698745335864634265643910490995473460245732534872,422939870974351110782217238049323228723979652382976876401926482686,10004900213916161863786061612681904044894875263436296825599,9612581355454494316046324773731424893888478048157294668544,422939870974351110782217238049323553282152227770114286871417858817,3464723423021884299527923614143619344724940876728886456800523508689667,10004900213916161863786061612681920972365593451028997745413,422939870974351110782217238049323553401011402701740008752794577670,28383014281395276181732750247376805451610206465833089969755406634928876295,1904751845320213319522342420697177124735836115888788831966451191659262850381097737,2238262014431840615249260752937940912477996043800288525308866733433912347115170570,2238262014431840615249260752937940912477996043800288525308866881061916930828872459,23071475821357231687202902055540468298928975104050107692664693247886456626705672743693,1904751845320213319522342420697177124735836115888058605788716923027276152003144462,20446481443538913166225186149608210,37488324008449295297300,2228525421439308221874971781909,769323144709837639479152015897900116751391443872131862,769333375801145554215667973573156500222573392598149913,51628402218548719577956386331991652765474142001681054316112669,93912854803703246632426130868021229874893273967391,51628402290384813609887451446559874007294139539499758302538539,696982703574217583366856853408537700707117,168831915257431469141022581931340966703,769333741176527663687105194292866280238268683170097968,2139382857244862179753859853105,6302322144612387597300325428765307427080478040467556281138,769324972166845244374622881673501028339318436226542387,769324972166845244374622881673501028339287649900964660,769324972166845244374622881673501028447426817515989813,769324972166845244374622881673501028339327232319564599,34093528557769791253308,32322316867520503622461,769323143639396422772381822857961575162056446091143998,3644649025913053013596536548159,769334107221160800194909300060875820264896369039649600,10142403264407387126731452153736001,10304662541237634246401288803167042,51628402218548719577918274706896537371753964083403203737299779,51628672048511756394066417059853196401552847792911933429263172,84415876746694950045612314105944189765,6302295194155481755958698723217160294071978327397325089608,422940876217961920027279324333365883099303670378376939013886323534,6302295203655242398609567691590682506496289209948067736403,30505942512520507894598563736070996,14848516578636869330168854129617749,51628402296377335742976755934696813966739326764234703596039051,51628402311346400887929196348668504944627676522305678684334989,51628990807583525703512466193171945469313489538259989038377878,6302295192693935495350022096949207312852540965154490428355,51628990807583525703507012370137322581018741813050482323893234,51628402218548719577912830188376626579180391210445241811479540,51628990807583525703507012370137322573763120517638530916428795,51628990807583525703507012370137322573763120517618739707128829,422945897899269409792803008086656995551033226256402972647858908159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4003199292249679800970311059396902038380328896630129374419718700160336474052810195192399114664175476976875484214305913830150964694190131677847499423567007730914792014709533548833804385947109314086775042891801366027878861740295829556709009821694864379898429153861510477327595531752247521174362051314754652257537849469646116181114696770123955201711838010400012547327326325361932744468058444431679489158234619618030621800841234494189924942216366417075839252506024035504134417974134010032607662191617128794292188665827602226702089865182575501852119684589805072155917514942943917939764559623797836290927181124530442524670233434857088305925832199022272175974133396460223149098258667845241770746828312705647053233058839896552667069453070490355734798805611506474579862582387185987502477668608536467858305110986897690742199802437031022485874525771843241122715957122911367538967829609232787732488390290740336960461963751115921051322344037872685760423813247527489139732003110170691300190936653366699138211762212642233811821436532321724992632414251854557904294792990760687974693905702329031531491127342076960699061426212994584671227241046287103895527908541719931535082728458563890107495530392608477531450223552852892609393267200402689599684469598362691612214363561568376740094346535701133878590664780948526839833910257811156628763703340152503950954541876120925389243825646591981762674277256418376396680969443715287163415072859145404527909082053726466749521217836857132359228049741522706418760247703356176046626347280141398822443280755452405529010203227131556401208789461678908530554860635800198690808029675809120607265854382661220848198610058432122180977845767550252196935188705703075560820276900131147185354067974626406634430079244632224664599433124200154942953056165147682646705287402381040384185339005773076957309511958490789825060619076978560051392909345182714218670660684626895530872675684879743507771324593384043490942910133507546435422073284153536535134364256817339103611639885084336807924760254767845565407042852615257803653199601718940352194784150961429231041929932310694506538720184880859928377453799732637080811723016048108650474861959214200274431829375537190669660836702725032994537748076806442064354568129766444801041660463837602217090297752084714452109819012126983378869187505023754674518670082636115712712247266598755380488251245895479116268272866332782914656127450291296488620284844431720498266686988644292456211294276610793234526139176602903419619264056642698458963539484838733123618713273267247886904745678232912559048595073675603876770205476579502811602125965402748770322171220664525703959715955536777191371292801075193140582975332034123287818102233575980354930340114183042649918441792618780725140178624866193539068540170851814975986213514901164700071222705947611381810982055229431235714788313096381247992755569482730466967615440407953824064510636267344914092066806620500234848461424801471140595569043744260057106317361646130416322693728781411180903994299130133603907734444682301715280473734642653336052670104751828186666357476292264306450990973938108842231724706727757552435129383488180837737821908724053036443747162024486389994827132887799396955588857556255326408517291257233300477930993054588851174737160687848128001023101153570172736409944143272888055840386229437519836688617357468583790763281847610423565594214734549450993213404600933342502110180703896144145762392409891799544183807469042036882701612615438781644759947700567680175024710271457418832124173470175632718)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912854803703246632426116359878376873015406636067,769323143639396422772219494256495033307194938545679532,2337507671391592660293560708270,3783299521305122719464814521520,6302370039482856865866917490025352768512645629499263036595,6302295201828365351945939043836076466043711294542745709748,769323143639396422773193119248158766186636207933631671,307104351286022946472635576,769324972166845244374622881673501028339243650913676475,93912497991788045591599830705481743437314986880190,2297839182273552999923379875007,3464723423021884299527923614100058549461085410933392021465841472679106,769326433668504356007480016989827146404753060572441795,6302307178835710531835237145525186555658241272527407295696,1862087911828140880508190338257,769323143639396422773193119251785543591436899929304275,28883300214535773545715048137534752,769323143639396422772219494256495033469324525131017512,6302295192693935495350021691251457733807278391631545118076,6302322144612521565124333104326309884461551301086405733782,769330087422434336429890953397504062120193728137407896,6302367043769875817643343957526986297839908277417938267545,6302367043769875817642679343529093839903456373887798095259,6302367043770054267160410554394349448961587312046177004956,51628402218548719577972719884954771137223750358434523403529633,6302367041941348352478883345914504983420907586523759390145,769328991296206338252621032318373453308902079231962563,51628402218548719622585099317757487451126014548886693346029003,422939870974351110782752521297549485156136961903350013988310887915,422942884890424451199069525967677809581169981536556454991578803697,625343360576706450313758022522270845622959464792421951906876501503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 77052180988877809706025021233373168166812053306390024565902718989993141015225505748420182153772876828694306570951968102508478675067960124400590382914113159121812341831146106548207397762013612205220805391050738276425862008674776300694693825921286088633650249549692478295591409180363616507142869873279969171794460009236414103327206699921556612526495108008757966434174252414119484467987021776369086262615097754996172024528818757265281885168713820302050059930583699242748643586853485657203060785083536823037772829460622280989753181435748345332700167432312250400104683387233724487712042562517331078322467510373866233714954341078967129422983428277672465070871746755590209553558229876584474460727597159690758476832262598117584647125329449607797620290350510624846711146161994198957811747591142768076033074961659762312361546098704332998460962369115129456234193924021563440218772236876548082951566822443443075439035914478112651375103765753800503502142762278400207578437904845907979698581294789369303395782311246720870719909660096711635429348920391377044398732227507040164188587787457409006187457805694757868826112949594149292332421914811251734816826883938016629395375392553096428600029984366880953716221452577671520621840959101095724851631512064807365238044134873345755772673097005036813832742719985970156897921647226720955092910181158620136484060932504624509085821702507322165309627376611762385313019018223785390127591298874230026369955876693143562265985119745747128246023419622567804336363814758452115562855105029756717507140951044045274372013429128912990905021141015098834269131403335762684292155071803114094187111205708365334593641329244913780844130197167368222412335177996186168344883838894629901122939309597213875478012047178418535294880207348949583549281834962272286333315716861451143516743075220364095378988178772046649661653605195100014353586831619163079966714940991353407547026764142432341214043101183275302401911642302599284552190748089459460011445433037765022872417290929949234431590014354635586456900891591892749468352057591922253784717205659499613304594843028429712816282553133035304042621364543685972515435990869286011004936468157602666659386790147868292385768444797232400056299102897993565749881242150511185274867072949494738846294096705513520590332981751643718815450723134957831765187946754200990008157639801971459370485215253871324350026417013736307579215509839996579341366663579332582490210670011864010590391908748752325018725792780391700039934068138812589867643799276872660539129741025820231601162040840720224034046210472726615848471335013063401825783310065170820420669886694637885507933086832834301657615612832153350918621398602346044777922554168610395596637983956474700895230392239095480669242071392512943784857961599680717464270256674904192097493707194045877976803034130752154866177879430290736571336154842944862337315247799556153092024941198456085159418869852411802830126568902171392219181263391231477264674418060006499272132067262240616977768025141551431912)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464723423021884302526195160058750726173250461176190640247496561143368,28383337896203586468623548757978559186037555381423828107274564798136987213,304672625551501635699551822,769331914656494388341148375105008587303518213856570961,304677643588342438729559634,422941679686981051982514306359405975731614050959558925838963715668,304677643984659205938884182,24503517949301797123170526361595480,302259497341767511475596891,93911918172426840689353892393472144554048775007837,769331914522689919143806629933168087023338635241205342,3464734949991142136409334931825194531045192820631257565111108022578788,769323143639396422772219494256496066631107840941764198,6302328130921756054519589091078856691980394468858660138599,422940876217955929332023287138353492724038009060294529820438834793,769330087422434336429809803937539946077549320494919275,769323143817807831537927090236475517916041532567989868,20609394366009710620387681975119470,2228553225847373309856448687727,6302298199368223517627825009829747205347271963399085633138,2436488466673677724692955901688,6302382007718114620924765751647160566087718920298926714671,422945697228272082238055971562764376484681915591419750910614843246,217629966953473944232963952,6302295194155481755958698723217207442768518488371925626737,51628402290386275156148052148223934378191888873297045053779826,769326433668520695542618203068194816453041556708142963,769323143639396422772219444732845585824528518467039092,769323143639396422772219444732843961268047736094863221,422939870974351110782707947037717551604031378146505465178885468026,93912587194760864264948432439401958094555202203516,249915310332793356762895686434809458560,6302295192693935500803845618458880537389636217510202453889,51629015327518025698109775460655878117017482747702943220182915,6302295192693935495357998032841302526029922388666959736718,6302307178834283278695354453328786580852515008379337584534,11329638879757866742600591090458634495793770396,422939870974351110782217238057299489352528950086227346925760556958,769324606791294345543866540119417997958046153167875999,3464767862091034708568604561515928492432635957283666432373575300427688,51628770134225470879800274909598046190745408370459243742965693,1904778085871020186390337176134372871572338703815883684099827881717217101454716878,1904770848644330797235635971816516539666547946166992313582457640208037624100630481,28383270461772885458115549832727951956455256142722875837537169779568095190,316485695067292306037271251140687722492027532540607072156850496867427873569262679650992164856140932339430906244575231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 116720163906647877242156817596883965086275171720231449873003615728251594823077981852274854295522913358068164738315174565578555425065489564280840210376666762090948843693363049426741169667204066216618801029970413368475402090588017563657645546406984330259534184540534056195249351723191608382224867432511485837862587137728154080483395085732092903672856333231114804947033404297061333194328108384027218085682537309063169538412074843375484716026463782548987736740954406335770406049616330015564708392704431549609386042685455615713593890310847877145846812700030000092027759745958750695255651685341699810763412359937821886962159640682427545563419348229260595971029796130916699536697191115881759061501189149924925695819200152696003137574950991578655556224883966774227517826661506526327147820693323199922436065045470671758548369114565101655261600058878405694904849795781102706934808018850845957716396152561809238739241848919531926459698670564862339657853663935044335673607575191275497439313364029702682488577647717813858751140602375576878392054480039125522816900239756684677832598268296584450841252635825699454546521673619309257857213013918161252075160038868839244871329473935171445724296689141168526030260589944114242162263409383109500601338050700922223503608817217882272761060395399865921786019208525667920496376826793616119985258891918311127903422913990898857490497930576854500979652211071066505855078807137151662104126266395198435366620388613740116055901738488707597100115302429211699182312218481039743873037083707712850074884628943283170990858834064070733609436099211787076412871034712576242960110545634567951291894813261176050466023464943624624529964602414476455456019556425984998888971549825977327310071612860340545115643299811876976532263879857577588171971194244952750963293501982670564751681746538938973291853559587720466167414891206013440941615194122339190723433695612119390236530701677021983313161255972719824419652609644627854118615355822590758558709010022971747608776953821923135928396709433560335457056339800663593869751741416993770615420305652098543411143222949967938050998208627703529180923375925428169099710157164929406061367990288472840655682061362724338892315944592308035597746963316424574527822167944745938577745644062306185401996832858649193544038058249151207304933880637141996356667261935645501545296157371879666905328395227723192808155551760323310848068896346669956500799575779739524085142902162031417514561618059008531039336331879489475018571217475973107472968346506001855883917649032464087171690899317188547845665535096204015902902115282443053886868556358715961994174006346346010431008386379607717990421404039282500390134463986882940742584632838059996784659099629883248407250370648169291404391642583745065044466037553486300978424630231653404215034003419594887138041755589744374344943938849143795875034230328912401930817225734990698547082772328114840099091260700544579004443707906144294611525812488647976409192168276253265375893421516193433299453011693827024157184688667372968973226768864112166528)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93911516557543508639246379566848505197125988266092,93911516557543508720455253399295688694923930120512,769323143639396422772219494256496361472768245633397057,51628524928949333029378666192526490673499468596265344627388745,769323144754439129876213262187021052983778890095014218,422939870974351111148217133614393056662055210599233958825514250573,769323143639396422772219454642410676779596453210173774,310731423965091309408530768,37192905966481296634197,422945295371167372589310992761876134531716449835527125267379401047,422939870974351110782217238049323553401011402701830019171616338264,769323143639396422772219504160016380842092446096830812,3464723423021884302526195160053306873159971584150395330628145932153189,51628402254466949370843178670330124035782951832369274689958246,6302367044500805085825862013496191865319728821874143277426,422943688531214802299017381083288842938578248847996768683633684853,180784175798904427588505267738562015606,769324241415885012818136870341453329052548769349120375,769323145066649562655641986162476036908867442238042488,769333010425708998235646092451663422510593647064330617,6302295192693935495357998032880916613191868295830943576442,104508518465452480920612734015632680148686273720701,150207221174784378946831419029004177566586583334023900915479936684833246503986578705658245,51628990870453307056603073701942917597171724847874118096531849,93912810202212849571179833287703403325190254637505,3723869935610359491758892265922,11463971533655181473684828657121547153686409726,93911561360481731856283907288366137178837772153343]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2039232028158313986927275382736349767511431152416666953898558623317305329154986301894391269214682287378238453036734259928905718748040715189922755953634730334843344536890892975229479186729988115275617784616640914170075083218078673442736029534919828192672453643870286960635255366171723233917756302792644742429195214328539675129154228100892922360597824740022682763181559354742376985951525209846362624962903926751921440657709548863271984961753284100178446458313460116740909401045188862736474997864601620525230957134187784749675639834202700888024318530150653006841288575792447222360235773316305966547969799473715307295198450663110204059917493335049555781820927034740528438493632532291135596037175218409018998928459774248750938638693632502302784841471985517644191129567158354411409983164619427330275053129024710091296651442520181746829758279326639410881841390163042471688034916504835966548776782844915900993000528402397277812553130336836623433733821748699148487393856473756592971863777932694492520283104366362519686178940172626306387584206543958732308607773580656076336008439546144654825819556460870846002671840825429616734288213890444442225204306340055348700620280319667547438500046878584248437160331822546955390184616495782592001359634787951991618219945911204532256857204312178781525599761875016814569463376373861466510329686025010323680856510607655459476632199848109968639850938902002518165806829429124399489773552710003152180827348693741845915476137849188693112755395368105462365491165938739497893273834446794853235018749843563096298276643813552207308247755028897826986918805777518165597366213247928391373917380896885047234681707745520001361406423420428419097575578868604909454999177605239622753218484080947751222767253045022528170294895051550500959888456734892134756220810657623659824909807537253117874532786147574129033412204698977074984949696238071415424236251341476096509311004173566418134393388819502214831684338615171852474172225322084824796244533823594825123074525735684816294277857455491989328187384484601755728746083067002303778764022572432098307709143713191765219560778885718987835678992834330619438906384518434727266294093921946409074950022100213951466504432369269021760107011427627601514118108941479564488687849193250216400834765865385836392701436104522691287510768461878161583782075186398299080279319447162684271495814253406534430642853891884824313086484587467621068326940220705487949300205574964493013238911531131014041671946359252562322459431007334191247519653293611458183648658183860115655679041785561945795201255085828885831195643533600733482382440053618341579560852069899852106505865264212659921594006294797313069008645447079097004252329185408154319178974880766498851419792430606834112845192160473942634903040896732717449442556822132077610556248373908377827221494310390502108797489925085097359228033468586849844187926899279898972360439379018940920379503421396159886029174969715183059341705973589044653156350554647978328007204349196616)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769323143639396422772219523973102228820074747571483141,51628623008664679197084265913013424768296994929642333573231122,11463808173528260331931999991855202465624633875,769323144888243601067397001036235362691726653168824859,93911516557543508639186943931358492543394931552978,769331914299481000058457439686825237292527125068526292,93911516557543508639236476046534402298911890092759,6302295202193740761278664773337474028317416670494243173080,51628402230521706544813659940595363408644078070627752802824921,6302295203289866989276841961990237652854628935236192580314,93911516557543508639186943937262891930804141961951,93911516557543508639305800688734473666298788459234,6302295192693935495357333418833500503150431643363433296614,769331914478088426088289392080264904670427791668556520,422939870974351110782618754945959900787904248396969818731144557291,769333010425708998235646151886084378461108569298449132,51628402218548719577956390320081407166629151987893560390464237,33797732151842458153711,6302307178834863103517693063114110405808669985413147144951,769323143639396423437969376423490545172062055995552508,769323143639396422772219444702620816119970975328776962,769323143639396422772219444702620816696528484655444739,769323143639396422772219444702620816156034956719829764,769323143639396422772219444685686114422206276148114181,470665931796083476775899093589093811805814710565285683440321508104,769323143639396422772219444702620816696519688562422537,769323143639396422772219444685685671628257929342857994,76737593908559479592624039930981528060613503057318070669554444,628634369298919256822776135114600677872556700920889985639459861263,422939870974351110782217238058629691022830384817352647132839162640,273225343558574293853669525505119740292724126440464907874617521171131877864210,628634369298919256822776135114600677872556700182551881315180098324,4071374886610720960105501495378013555596732181271543205258439449686805,93911516557543508639186943931358492565385164108566,18335842428562546258158132205688986519358713785891589467221671958597808411131173712663,3666975686603461363185496269072719092490239743099218819154914754966296,51628990864468459502124287214463837114566223444001623362515739,769323143639396422773111989603693035639592118817698622,28383162621985815096516398296827923668287470835205124333835514488043090839,769330452797843669155539354858748125076246640440128443,93911516557543508639186943932539948881629077058496,11463808173528260331946508873136455445632005060,769333010425708998235646092450450364620352687512499143,86780956685178168814761303008113784405928158925910001935233996,4071374886610720960105501584646357807427816501692602837952031114179533,51628402311336901082663267705586319923359367222001712051270633,264782501767785636594365418,93911516726324227570627538978885990971978118607851,57421885061286349107757733828437019463603509042158546885843235045253976942704343736376961107960023323109539591167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12144720673423831245642561785192139286665453696483465434666935428999278516473391395875599672296935968557533751551143111176604311152859132507282714744641926389704129604730583600713097316987080410537230179544857674012215585441306535157426770345331032628804542656385183807657353843233380080712711785991931028633378826189698157002979160416510028001370094203830012043536701879341438641953365357418540617300432443944312245309028729279156382282511810909008538620819803632702391798400900573176009262565775036503912226814876738416574061830847824449866388625368881746637388803440219571996032537406035861118003000985429042098653604290569111875952789966771262653342047840272307149746351108422096203895892542188716852802519486053440003618689828834529258692584448675356474077076951257058601953772388368079500107852241718735512069770814910365217798253414021958785234741829458810336531120643128122606155862713829678727585153294291932587230478398982222460313750431280713749052501134068427568021983690541184124032124541244533758795115245653095611765134513570448573746372403970303401721310884357611951925124799192393841076981305580353857430163872946219478868510550857292333044177065393175064923511491106528774277659251345092564643727541097972411051655326879953233127433646346364168326228904814310323848291423023992366344368485482785237316043984053083332793317181822011505931674441247594260267181136822003160839495238078501201271128445582403502042936827060193643644109841511228765081021938176669067401845878904119634926697914590276691423787566013845538633566039715466117972839914383096215133287506381802706367656633586335437881858277368623829310539551764864608589145379960036254989728794887092085645340047445963334159321093710418298718436924512888478308723155180107596000632647114701912935107631113692589379509599791740677622605216404368530272232712991344680227933498581250205627503398386986753367097734722441675129021331910915463304731664650226469819085975750599986304883440315065978476675009917592722486359822765136889851882592062927879545983751978130064082443107560766994340422537735328232147206281541764808324199247446864031228558540886324343788312336705218136491467986881282804515040115051310595464697803115568216924012512123139260447856624627662180983139441823964303195237964041688593319646438154519669456211779511448457003638974337273782813942142177232051484276786609834243352571409098955919248359809778323936250060545099031631289065277972420985224130949942096254531177464702485848149477676513923882348224914109866284231134743860330507533350989624332041965903995980041097606711565514316866844159689215930507412059645235431833540277448388738335747012912555361547478036338088308599447801087627461916267832460989413069262595858977263577207958783858246583208159219025536549725106419177442420687521551505848044633811990163630426721716899133322205071397080194211905849347433375734887267131901885407967818247395238632206981741210777477101958050423272102816986816711714015096330106710911816107335950430379356488524400230700666258521023205246882238058339564853149293697959293912636598)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93912007375385702468746738001845353691442299811043,26288643218775942192019537960019319011312092165349023450266694642520291784441350010095,93911516644656459509602300492349487330415049192740,93911516557543508639206765485591012634805910386013,422944692695820034495918948838849807108752977147820450072394741173,70273740860549499303257322270846253146716578275768306186894971378846517065363873242430421147774629375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 28440268300741325571490164559837147910839631312673162533898880582184637932499075175779999903845108745343890275456247019866765682092808139235898026410986608818902332355976777618747202441450068159834513209368741731293342959332880630194829152569615812974996009182700705163504730593551944347210788074283193324854744898016516957362783171329902922560045047744201160927647836849794456556483849120759288041683632540241670810873360948082808143108043326129571734983207543378960732460785959692929585537912739253392288085291180613848544383196450545125166911957884136282450419086813154514519179805175272216154063216903966022549408347908512946409391697935474648014417475009328546407889668488286992962844477117979092199373705364414847878273136857097176333410229542758303850479441830357853336524028786474603620472960977939216729290804753656618522278320889256459422894849938759343442051976128937730495191627279886264575810274659855777561531582267746930158098278420815324122587372678720445567320809231415794710253622585700444425764500221164601015426317686413526572204819969637584390934781119422316002917328712510241319855056122857065437274584099727411372838684647150204387952889383278877438452223105419455966772530328954257845018459035476432817998962629251523918656741789848047944729459199116225093952734632112936925240712683330468359624670433685691005497143039952784656357412957009609443866201213096143982055343503078959851491600437862831445267487286315268064167489390229623637788040370962007643601462515691275587396758623818828698155272356541485440477224643690996513762058452862950932188002008851427281830609410390543338035277438136567135580430352022415915121666621371760632578605285737969452120494986446688506189945854320758112368135721043537719955067358484658247317928931607136954140281720395790123253632745255928384016348242490981129206253007041426140780768830867592079946357254122074770298125292618433260684714757379769502086068267358635626831515650316711279593727299654252893208365301774017851103950889350342010937621527854706475415612090396792528424321106757640859209809994119897156205998192441570560096146409542477833894532329066208978285487339316888084593142709883531551141799585435177052428892210125288859806066997613836200024673219817599367285463190001671295920901246052989767300469667411256042731598289411432916753064980414931592717181861189126126939016617830359884431653804373460263903486959468654467334366388860709994966062000740725008706563253837256976499028005115956321996823211758666052859007880132345136871590622144143190994706067271731167881804895880710071511821668581659390836731175650647201848696928130183192533690259816790002412329337148844074066060718465288248223959180948719416374163761729155037230219457622794357776)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463808173528260331946508873136455445632005659,93911516557543508639186943931358456501403773056540,1556445694051533461239040747518653805357637080217272142155846131641345013319538104003742414370,93911516579322245060782115507381760967452273161768,769331548924093446069149483937191309485740543326828097,769323143817807831537927199189706822734661815429772866,769323143817807831537927139768584937036395426132276803,769324241415906791554558465513027727944512886795417156,769323144709859418215573611069474515643355561318430277,769323143817807831537927090236475517916041532567991878,769323143817807831537927090236474337324420815156426311,6302295194155481755958698723217207447344247767374387787338,769323143817807831537927090236469762459958286549792331,11463808176851411490663712270849066940459398736,615287017505895860303429474581468821272160,1904773561196286991667356168175361827901407774293454662566139431117472349113562834,11463808173528260331931999991620892139699058558,11463808173528260331939255318218767670583768965,11463808173528260331931999991765130473077225411,11463808173528260331931999992341591225380648907,11463808173528260331931999992197476037304793056,93911516557543508639186953609259168045710262810623]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 31876635661598183152432418500321472564596229917752253909694309226271469891673122199474329955654109645369831735640653867467132712290470441805659670768996463776106575086957726468729316558888804538796207764896063590522534155677349195150344543918190863283407850064474836808587931370660930195617249622665921927420657396924115433023322624898485394945807739742879524318277830082836104441153866593218400109807937283100684601733313739531588844888992018882323287069160536266264792945802239019869656326916544635585293732402096163347942649226963450560532089489220354829109238908299136404424874597836599390817408511846050565822491135691592299797355888092222466744298450673576817324240076040125763904421547808309549715855682447014899915178202653994173613212677306909273630133054263132174627802691701720611519056714627332711279897685357322063332202181187267044935863661408249070753691235852105394638635313345186572672738688522678207785538736211291638026255690404875749291604054854136668690189533299889574715000204682702600915472049281554220052435149128520775955834955843263260117048721742543455389690782179293776976274976377974415607024869875737495190464256458648947050972052158078023240573035213544514535945147749785887338301854170685051751094567355704278176762421907590264447640680237589489489206631327345225705785769211631910586038741586854208004179874818472958331776654887305085260497333579982198546224181116712404751620721864878631058293803920639912443905588933889742541010598550399284364418431842546918840028399940730056847146889378330477886991316711191444128054285444350495855323924407530985678610628844795500412288411021380049607921691279078579751293414408262859763205106455697831158169660967486671874309162944623332135128846496240420859782707783515156352661698481708740001816306017211424867595538092808366532160967207288466781889996771765990648248655842130957790551909707767080428072034234526204404444743402198336035489666769596706835533176870079737517608599591456014376003734562456109613722423037774039663331555312272655347933236852739139475212801837641463873295030161416224606785269201140601777580019754332781724452228434555487733636565812470008048409509467140262163357128588332055944606089909535858381223509808366399861835956862091136673864073653993460052243138215558850202445688506508484136649097546400339919187425360732257804357401012066182501707575468945596270519561806991258395205523668846155405133731737255149319740340871355912206441751823140656940585254823242509795788166223116035167707532437898968046803092776484122824926870469835208881373635405612624734015961797781449648217671566446992524736028875038725254251096343416438977448237107266934182551561244609346303102557952023000625509653202903306922731556565917059803256288757981602379174732828006422129786338406861294970520013128380530752110347157324606960990858499082160904)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1399390646182648966300292967727156195244179]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 148 s20 14336 (Replay.Compact.unpack 148 14336 394831679623559529328691926800650960971067970944650338623372685713778357567526912825805964549688353105373020877760277152904528272713596757122490406360782797776870137109876527321111148790534486373295593197553496601669084263741731631993869952109603627477112983798781316188887770601624419047482220268312752210502967648862500057221049809255609614840599446983991478343795426960408136066709435589618119002940117418687187765459319730797916240621011434389105799221781084259364571526357361296089109224346310248696214148841397788475760696258505617826510134994341298592810754447365502157769626459133087940035856818103061566571892982684292004915515011828155245419032357085181449333093084763019509389235652087900643823487221318568986523201729108181375965398580000677933743444165814201992924270)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284182043988607200800331144370082854150148456557234908261515264 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14483
  rw [show get s21 14483 = 231584178528552284182043988607200800331144370082854150148456557234908261515264 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284182043988607200800331144370082854150148456557234908261515264 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284182043988607200800331144370082854150148456557234908261515264 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284182043988607200800331144370082854150148456557234908261515264 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284182043988607200800331144370082854150148456557234908261515264 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
