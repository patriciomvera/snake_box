import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 20341837570051))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 88520417992845)))) (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (.fork (leaf 46732801122323) (leaf 29139004497941)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657363) (leaf 117108525670547)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 6715326495144419672198)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715631349911) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007049) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))) (.fork (.fork (leaf 102815008792731) (leaf 102814874558611)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121506572181645) (leaf 121508719730829)))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165847) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528744465) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 30239321546787)))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (leaf 26940786663461))) (.fork (.fork (leaf 57727112241189) (leaf 31339370061861)) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 97318390292645))))) (.fork (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130303739125901)))) (.fork (.fork (leaf 103915728511141) (leaf 130304812916909)) (.fork (leaf 103915460010125) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))))) (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026184060967)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 131404458762415) (.fork (leaf 105015105904783) (leaf 7010555477762724118670)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 26941189333009) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))) (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 136902151184537)) (.fork (leaf 9150418326558640242840) (.fork (leaf 1531963) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 103916399583387)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 102816351084699)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 68723570860085))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 106115557187757)) (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399599773)))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 139100905906333)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 1581121) (leaf 106115691389105)))))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115691323553)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))) (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181279307)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 5167996939) (leaf 6107521035)) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (.fork (leaf 59929625469003) (leaf 59928551710733)))))) (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 53331750363153)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437)))) (.fork (.fork (leaf 119311307530389) (leaf 121510599237781)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 122610110881991))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 123709890978005) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319)))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 70925010313305) (leaf 70925010313249))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709890961617)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132933) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 9150666052579048063176)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (.fork (leaf 132507192074417) (leaf 132507057856721)) (.fork (leaf 132506789224625) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456441) (leaf 136905775325369))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 70926889607229) (leaf 68727732019261)) (.fork (leaf 70926889492541) (.fork (leaf 70926889361469) (leaf 68726792364093)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))))) (.fork (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 116061638510494949099438144) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3293443)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3375377) (leaf 3457297)) (.fork (leaf 3358995) (.fork (leaf 3178773) (leaf 3227927)))) (.fork (.fork (leaf 3277079) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3391779))))) (.fork (.fork (.fork (leaf 3178789) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3359023) (leaf 3408175)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3350935) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3391829)))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3277145) (.fork (leaf 3211615) (leaf 3244383)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3408231) (leaf 3178857)) (.fork (leaf 3391851) (.fork (leaf 3178861) (leaf 3195245)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3539327) (leaf 3178881))))) (.fork (.fork (.fork (leaf 3309953) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695)))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))))) (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 1105999) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 647179) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201194520)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 12214460470)) (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 14227767375)) (.fork (leaf 15033172047) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 12, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 15] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [60, 63, 29] (by decide)),(m.upC 61 0 [60, 53, 29] (by decide))⟩,⟨(m.upC 61 0 [63, 53, 29] (by decide)),⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.bitC 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 63 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,81366276542479,151735020720144,81367350284305,81369497767954,151742536912915,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,433251877556253,50583172648992,59379265671201,59379802542114,332092513292323,340888606314532,464033908625445,340889143185446,393665701318695,393666775060520,464035519238185,85771840229418,94568470122539,367281180872748,376077273894957,393669459939374,499222576205871,376077810765872,499224186818609,19596021810,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,178140481753152,160547220000833,178140479787074,230921334984771,459649822396484,477242008440901,512426380529734,442056560644167,477244156055624,512428528144457,512430675628106,477242006474827,512426378563660,24430153805,28725121102,20669894735,24427991120,28722958417,398961164933269543421546579,55572861012,58794086485,63089053782,55033827415,63089119320,63089512537,63086891098,34536232497912903700572,178141555495005,204530908565598,178141553659999,239718501879904,239714204815457,459650896138338,486040249208931,521224621297764,459650894303333,486039175204966,450852653797479,521227842523240,486039173369961,521223545458794,21745864812,25503961198,29798928496,21206896754,56109797492,59867893878,64162861176,55570829434,32174977212080062009467,208931102888060,195736424386685,208930563919998,477245766996095,490440443531392,543217001664641,477245765030018,490439906529411,472846644777092,543218612277381,490439904563334,543216462696583,208931637792904,490441517404297,486042933760138,552014168559755,486042931925132,490440980271245,490440978436238,481642737930383,34536448719079703908496,244119770468497,230925091967122,244119231500435,512434434576532,525629111111829,543221297156246,512434432610455,525628574109848,543222907768985,525628572143770,543220758188187,244120844341404,239722258862237,244120305373342,525630184984735,521231601340576,521231599505569,525629647851682,552019000922275,525629646016676,516831405510821,552017925083302,31947657383,33021399208,31410196649,31409672362,31408623787,33021464748,31947067565,31946543278,31945494703,33020809392,33020285105,33019236530,26577834163,26576785588,22281818293,66311590070,67385331895,65774129336,65773605049,65772556474,67385397435,66311000252,66310475965,66309427390,67384742079,67384217792,67383169217,60941766850,60940718275,56645750980,302267762492004626020765893,274910391472326,266113224184007,266113223659720,266113222611145,274909317206218,274909316681931,274909315633356,257312835670221,257312834621646,257308539654351,556419732115664,547622564827345,547622564303058,556418657849555,556418657325268,538822176313557,279308438048982,266113761120471,266113760596184,266113759547609,279307900653786,279307900129499,279307899080924,261711418069213,261707123101918,560817778692319,547623101763808,547623101239521,560817241297122,560817240772835,279309511921892,274910928015589,274910927491302,274910926442727,279308974526696,279308974002409,279308972953834,560818852565227,556420268658924,556420268134637,556420267086062,560818315170031,560818314645744,560818313597169,552017925607666,552013630640371,30507002302834934255472677865918710,2317670402008590994683928187129,3723878398533908715133967536379,290175846595386509626740989,33946116849130403926272,374793864665728548109259012,2525699939344351588941450088710,2476109802223759500190707257607,3367337155829698736959615799560,311907879299243541086212362,23909610725211147211019,2416152845,4026765583,6174249232,10469216529,36780085523,38390698261,40538181911,44833149209,3490025755,4026896669,7248122143,11543089441,37853958435,38390829349,41612054823,45907022121,120960507810090,129756600832299,116561923903788,116561923379501,129757137703214,120959970414895,120959969890608,129756063437105,129756062912818,411265404080435,411265403556148,391704363136410020340699445,391706724319651455163306294,31289353326164871090487,33650536567599693697336,394124871286943072905269561,33945864629959086248250,191337842970939,200133935993148,186939257491773,472847183614270,481643276636479,468448598135104,481643813507393,472846644646210,481642737668419,226526510551364,235322603573573,222127925072198,508035851194695,516831944216904,503637265715529,516831405248842,2525699939344351588937154498891,2525699939344351588937154597196,110874169679,37635807919851809476945,111947714898,111947911507,110876397908,473913975381508598435877205,494455678061052546466845015,2367220645020199975997378335064,4100197654363700845708936089945,2476152119350389026210031047003,113021456732,2337464144601039569515252420957,301056917940763964056211807,696978715322273208257674721511243397075297,291385511383846930658562403,36750364204313750999397,20771653705709708026163038458679654,302267613945190947773813095,291386101679666085457367401,126291426936989628764777006963582243180,2535607094701117628934593089901,102823137647,116242747761,102286266738,113023684979,110874038644,101210362229,308311653576219430940381559,1709784646780773366659653855012440492937594,113021522299,83493359996,3080069778227238724361444069757,478750269027835068952154494,3723878398533872666537954611583,267197991683150166724317569,233350577761484703129801090,3070237586602510439716137668995,309522350427382525748711814,37783490022612003590538,2535609512110016986025940717966,37783417958417406103952,307095643360032216690594193,28485177916384302305682,3783299521305122794240196153747,170161387127468202615645079795671437723,309520579395827449621615004,470287788290532664729211294,105505984927,20771653705709708188292620749050274,32616671994013257273763,36750364151517326021028,470277161668759962972721573,67797605706495997883648211980384342441,3070244840157428127491185906090,309522645683402684265075119,20771653687573164220604610439745969,105505788338,3723877189608053071708579172788,309521760077484981921518006,309521760077451992008266167,170161387157184808187556202357419348412,70456386216624327301416111297609929149,102823268798,461828407236833154376339903,3763492480381354750471275680192,111948763585,301056475002715806500065731,309522645611327497235796421,309522645665370692764242374,4129915469156687636049094316488,10304702166201142054406405964435916,37783526058004213338574,83493163472,111950074321,102284038610,3783299521305122734857978089939,2535592580064181927612213367252,3525797111177821447951515521493,83493556694,114095002071,102820975065,284125610047548079492993499,299846219936483630902153693,295012731672674566863458782,3723878399419406515654096589279,309522645665377284733538785,2466266734841771506305476989411,2535609513438380752900200042981,34536232493505190302183,297430878405763610013012456,3050428136091370625695795515881,2535592586705838537843216519658,2535609513438380695726400180715,114094805484,101209903597,3763492480381408740881655828974,302266581756288516842918383,309522645611314291016176112,3733781915305984538622387294705,555392668548685884668290331002590109766131,33650104160455031427573,3525793483219698919142050632182,16815420743458435572145318164672261282710884861,555407955806749507813094831208873450476031]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 680640650162899402972911005148635322342984545841403457735139138340076795409309589206475066645875990898695637038428315721448222564622067045872789635574189039744911946282589447742282062977460005183845575434940178306973634696480308140458863006417012257646548809958087577756227394697268501493757354287329452315787863470580335057853869619598924883212437584173086369297047519923108723647327281176876133046177160166920467005173526000198545567021991742439955897577661479419064232557212732947793431907601321458335731840771864824133032888521643377553961192695312839059264998530748484950444906310282531258704525609842759294922011930165585748149142520650683523370065928011316608337820537621205697186861965619430210354211165125667793166367736038933129908685783012090650549972450618262544494752867071511896947205384384359831329097531206505938168618345721433699677763975806111131549488999371274309977264499170634350367953572074374251256322954782330530057699919774407529484851902785021402318481841784067861481782273894068139252540715252252440141564676587162996589419562778980837754848056517596474872519942562044773449403792995639123722248719634613928557552852358604432247108722561604000667561654616902760340248375655439336748016976871439280240993831703092826039483318256538200907178791638951747303847309782614683307862579000152049026188340688847376895488844030294767870498273137286362921932044647126419119463835984446793619845022288600985776963545481073365587412274734616132538122069440696548429733437160281562662022288180255851532916161307267470533703285363664802667703878610709490253889444482198792531951453730800952474264948118430402660834915676999025360271045826171778788573443633260364396218436963272915530204122041464887530831044098111714334820089660119390017484208491045962889403879279294860152032505235471954768583376416692117263870144265265485153309380605996783657761165259073232229695479699393037258875149753061040957954062242882483878014186863275381535742441008664959242513969448869926023995654527922185930432269367015787499818900896686950249550292520360240214092107439163672935479882785452277042015923438795512597455080269545782740782670780224600585372390179921396443169220543996616353469240620741908912843178396675736048547781216120144353605204590112280382655210156251316684444571499002198439436003658541436129296385816005072903134358503259145420098871770426025082394483098050441821674441860938742453373118459406449390295660959692123902531531184299474473334135577148588106626138272258710538975642830465384731535567056080545717648764639567083362941770358860474285732730397613471489039350496548063474421844666082228416068344729005328032131278233323753420235887403048302372973877943825464059527537780760581771637671966125077857392915284849697517924928452959081648681365485494055688014760158559424062307794196113444953645606310541120193096238440818861854014143956526628453452467129912804483020331148817138677689297590169851293598551413082201827508788620947351748240317677218246178880901815628184441378076089866024542507721201046017381178846106070091616669791899335734459163694640628356299965308163170399200877260516099685000104416242768927732743761354976805251469650521587474059548512375585419465241538709987612559270402075661876693196937748317133096498748911142659251953478760094475813494986161287624967279900934196701298078120690221621609154708855759292024274408466305668366074486796768778173945743662311520563670759153613951631718675610050467351371792773727794453653976040602106325844472812181947437270941461888051434671215726058703760693009639231381790366787104556196575556682112896372417731348915382357319229833166570647138284382943031431487581721130159000129554896411806385922718769278316857376781529237056358786960710403742122596539569899807621443576185228100168229290599970443549336036510721876596483035976526260581319247073051120136204917328681814159602482732167279670499319955586883209642136777118973038599213558467688985632596201568992741893740024063570686320826915130323034196576914203557418996382810123384888768214206782215160625909152544793018205700626752163662267213319842661110637760459889329896354945577609162338225664943561490411818129802669705792206273683836098590761964540368821190842976798757531226982180466499907149718449146368002876217594563413796412231220070155317243394904174377445572851810380249956317541068608831239645442166293701048101433585636596141443142942012465921338636542166235364946876915906644895511948779057053698)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [75729922594317519256485578309858745209281148339661022053995017,36602664210315653419531,24501695552863879513411458949485069,23203690671332491853376231406244367,25151356598886822673028006196384277,4159629665732441675994727584279,24989077542822864908519858592584216,70456386216624323759461067773664432668,372358007887384040822149662,115170382367,461828554846790351815905825,30992789678531565930422283925426723,3783298311641415349487571767844,4129908215306549972306515071534,70452816175774495827795735522111001139,479958604479581744309408309,70457359891139638563532955323616924216,110873776697,115168023098,116242682434,85080734143412216007620653001469497925,3080135061992547499192057729606,3773381483992360453135567295102,3080120554292272171703679980164,2832560357779561272978568680079,1938453072505124126963317885607733932200592,3733752895034952956850417570450,22716853402797709424417319644861076,22717170333583424789525594194350741,25151445798269497118827035401425559,83492639392,3723877189608053071699988222625,101209379490,3723878398533908723922275439268,3723878398533908688737902826150,25151356598886822673028008880935591,3070244839271966393155766751918,2535602251470738844641315820208,3763492480676610742045980365489,3080101211478870072072065389234,3783299521305122734856098255541,3783299521305122741453168022198,115169989303,4248750463800889492696113746616,3773381488715303467134850044601,3080135061402197639036995769018,3733773447659456241663342318270,2773092081588683954088936248004,1393934165665600077505982854654234948145861,2535607095586705459660727423686,2337507665930509660763399033543,2416735833167861145130045182665,22717170333585490824875045145940682,298640689452888005488022219,113021063884,374776154674522877107835598,3070166259093691429063660081871,67798417171261757632956485501488141011,33650104151658132509398,2476177510334501825987165655767,114094019288,113020539609,110873252570,302259202175810550217937628,109799772893,461828554846790343225610974,24015403004543193405155310282773215,3723878399419406482655862362848,25151356598887265412911167240442593,372366714822651027402134242,4209129124560900398920001327844,3000909317625070300434263118565,116241765094,4159633293247878345022501786343,2535607095586795566837647446760,19229903306034513293341548658430697,571731539559820266956078559138598772413162,309522350535497500080345835,305895129976429694563029741,307104349844871064906371823,34831632655246777520881,3050424501049698372594478256883,111949288180,2416744296976998214634350711541,2416744296976998197031158059766,454574557099129818909020921,3624823851101936661010415194874,2535573241236033231813224600315,84413117695186279659306161701256827647,10385851611652834860714722671235846,3466348180898822679940456747784,9612955464063916838501131592525276676139279777032563299085,3723878399124258614864468775696,3783299521305122770042350179089,32470161148251430589203,454574999821002989960434453,3783299521304906568672933286678,2228553227175809090343743525655,2179007819572186580172700783384,116241961753,114096771867,23909826915584906826525,4576057476125528865,33649779844097590301475,35420667275173707649829,36601258895891119215399,26861378024972473799465,20284846164662158320711406885868332,23909718829193849738030,2476109802223759500190170059567,34684040540910610682674,33059484033738884518708,2476113429001218344082526769973,3793203041324257920268679123766,23909772878986988360503,32321614270791040504633,307104350097061633353290555,463037037836432223131964220,37191554706249824998206,3793203037191682791817545257793,270826244341085788651361090,37486702611429177889606,470287197922664710911759176,459410703171527897864082250,30506011840789780536690616122512203,304684728561435151883965260,3733781919733707530457203053389,253900722036519262069841353059519664976,33060384698677232178002,1911606726310358863196350616404,374785156793719442012574550,3783299521305122770040470344535,6277847115115664653300059952572821637145219896891739083608,6277862078334847772246122687904876393734641628989818803034,6277862078700446189030833723687212959096438867518861742939,6277862078700446210808905206627274620752413743152027276124,6277862084547166471115746995892175700523610018927003177821,6277820169044021992850682690402277021905557126687636198238,6277862084181568032528373272420398769239055171386214847327,6277820180006622480879902536368875127972315596488342639456,766338759927525437819781166229451899287579484914848609,766340952179981434174158471756700973712108968813663074,766331816322898932927898571385139090948444259840562019,6277820174524876162076278207650184384782010790562095305572,6277772283674250161570828253508754305305913968494378357605,6277823170969500184008453402218216022860243838779363038054,6277847116212326213521865251390515246441237881578147156839,6277862078700446210822862587410381253066623233720176743272,51428123608937181442430795665179777457360983547195485855290217,6277772278558369933823858992057678574743569041090067960682,51428123564033273360352405108170675216748487699833564758938475,421299188530865576305849420902383035161299567422521282206226584428,6277847118770132484812533603232095989440518009712589280109,51428123608937181843806093625708472627104575742325087066788718,391706724409732243803738991,6277847115115664762194405457047339349251488337251762836337,3763492480381408751883483222899,33945288098829449794420,26861594246142497985397,34535439789602838221686,31584104822205959607159,29517817271173190390648,31584104809011551474553,29517817253581004346234,30108185121534821667707,31584104822205691007868,26861305980577678693245,33945288085635041661822,309522350517419322648662911,360275537912893099765470080,340930363831955191593767809,340930363327552033328272258,442483380261475680100225923,336094070185619924984599428,336094070185633119124132741,324003336069812544786797446,442485446314837330271343495,355439244482743809409618824,423142632912737698656752521,423138205676134613663028106,308303831273901293110203275,308303831273901288814711693,282918750245189330402218894,406215605402765844656952207,2535607094701117628935935267728,454574999821002981101966225,253902021276796855387788178,374785746963422407639733139,1257898213499503969488221246356,3763491271455336935668464653205,3723878398533908715125376586646,8600633083084024328786146398638999,30911660032861337989466484223644568,35049271596843900279592537636475801,67796956609947007405797159546214552474,696981374102595161235098419262847787504539,493256788495342665231176604,493257378863210619048629149,4120007120223468589941995541406,4090253029095270880087980479392,115168220065,4129886453165805148516367045539,4129915476241102157048018441125,105504936870,105507099559,475112864947218479671546793,475123491568991181428036523,106578023340,484794307758040261008233390,489619974782594029768020912,109799379889,766333278002964003490544700263919209765828809685603250,766333278002964003490544700263919209621713621609747379,766333278002964003490544700263919209369512042476999604,766333278002964003490544700263920095245573144763044789,766333278002964003490544700263919208991079928988799926,766333278002964003490544700263919209513627230552855479,766333278002964003490544700263919209549656027571819448,766333278002964003490544700267547610574179980669227961,766333278002964003490544700263919208991079928988668858,766333278002964003490544700263919209405540839495963579,766333278002964003490544700263919208991082130429055932,6277802213400281116594542184562027375622637128752949040061,6277862082353977220460927005614855529416350345017249108928,6277802215593158053350140087174895388672905452116952617922,766335470969120076759333040718180162127607231298278339,6277856096043270713082574043321780723521065805520534115268,766333278002964003490544700268756536393794609843934149,6277802213400281116594542184562026165958947751175392072646,30255578934535570723783,34682797512225863111624,93544713895070235278853838695759779533888798725067,93544713895070234791976971794132577938867869848526,93544713895070235278853837484915498535593830650833,299849024039714826052867026,37339633152164432024532,51428148119888562336933666786081072605171928544309863333106648,423138205676125801732084697,295012731564541987458782170,19797969280834683930549271726265307,272040779628483008852366300,6277679482703178689776604661430237709566454332576545248224,24795342688717003559909,295012731618624756815860713,3723878398533530386369204687850,3070237586602510439716138193899,6277736354847366016875440452631514295140416016760547185645,302264663006639271734514672,2060145022143449308805405610993,2476148492572930182314990343154,3819512132756706292,2416735833167861145145346495477,2416739461273719756116578145270,766333277378483244247019392924364159741744119171912695,142242811982918922467914589701793059832,3451258262443348090552244961912810118908347766260542590944632025650169,85080734133505068915752721102109676540,6277823172431001843117427803361962517232735921249084380158,304684728561402161971729407]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1986829196934678096643720781578518004800200953056724766843091472629445688162761854070198770429756940437993850854447917296993637369695326326743640335044430632446713813686856894002652207190827890400696675353404678310197840588954499334846539479045004172407551375169070563348041543597197278452363856599907024930296946985520088779314632673726088312351920208349367605506744745797052752207039288396682903739894515672107624773053187134809624439425271249310344644497333713072259772750129766563827422096369753788587617170088370339434804161915893101235588976138153187760920944946194030410327092491693595394480409221524658202549733117404177718765018881282891863507681738707631653353661873629486972871593829913432537042102598632451370011177917915794397576218213670667022157551167093254926337999603026527637089061516157405549006893490383752459632818914982560276101091650153110149050430280347437332618369646831192458259446688054615505415183149026991764655975249226544637698552723052665902346856748339525209173061320385451281417605502246807955046276636888095730169778481906352098084957630340899402165589812713017320538170978540162762376273533617229844760265832208583986180631660312269915607106547654348831994033817345900135010190045031563940019851754805515057032787698645340183200447339555336605346437607213785763133199305505161349108006654989036292167590818923127848694959052105300303486512092881738108160738271286619799885719829745724642302715073711680564138008787289127403379627777102222568993585357373026799989059851513450069439821403476854130887877073404283766657123487252116998255273242860925702217329089452161823492589953045532320953901230583071598571473884978546053134318072851965550038305085012145263598747228657962385760714693735926951408176899659348411267221003387915221451753525902943064516528462531606146267323729012340139647298410727401861440485245239683493267174759703639949053900353580387394995096298751855823465881572858108890654820296143721862901326806231728993355411062870621652975768953739058956993406668696815667744818569775052592218356807168432766552806567202356820125315099955397589215384770697461697610059009524200226607449397552955482135680418785756279963769412709486226290755237531436193739533039114439662412342497492554558346405467147026668167421497705976738681445541645813287378317963194089179574013221192061128270991381066287672334693692067936951710910397408046104013224112225960438284785197815158147880326980415538067237762549017858350580450166509653053270515379083623272254913498188113776362844161167872474964499709097756671116994663524126359718924117806111822817937920565454764490244953041614235235414870921368569031391345212508399716436303069281254980092131163988749321765980903297636435624462547851056984035244136626821437871991353568509790532686540432861547636566889553010697674443637789876331693023106215062411661223481395060052015666174627013631904628409904621643460726089597574020936838006492431071421781940601908482980880054037705818902846878455337856962424309753190986119047464764026522203348590762334754769074854865595927208887149862979287516288723341614822552049666078316794560138577433285114825514426809267053562309166243004307716896868532218236808641632461337703301542862295523684554164070627835647956638011320184400412249804206725614231570658038611984823716073546656748286314295275460723731120358054291935829743063250530664431051996395776800220473346210392871302681986412366907381088044488694838007173779158824603897384455241155248353030764859579032433062318041951672634765032112342732725822002685949716758104917831116583594582876869829261101669724121901468048551950853966091378828124106889075826306434048428834062151732917741151564019670287265606760689172668939936297912428641750110083828393122456673943686520008504417944422018519238444464280794620638211479859683323239463867943102167261049217426272820027620664612892261833190582415934360442098808402529203773100618370836434530831558199615102696544755059440764176)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37192960029468036305920,421296175056100065825070868360578912102310360208447475036825457666,295011698492852656843920388,302267467019820483630142470,302267467019816075650634760,3733780701214391954837116490761,2179007819572222628763344966666,2416735833167915194939288753163,696978715322273227600782983254887592301581,421293763937871931816121359666605448921457729217588450095086834702,35569592490168375710736,421296577084850274418890403766868885185316796901848285355447817234,94230123539,63810651965122397204138449283530167318,2476164203885642158507327034391,2525624985795799388758018593818,766318296228415366075142690424829941252254259614192670,2476109802223759500195002422303,3723878398533314149815147074592,4129974715376321939257698096161,2773168248785530329362929947682,2416744296976998106865030304804,162184964348604980624268238839980659749,264782796933714012697236519,308303831273901288814613544,2060145019929785945975989376041,2179001772729533281170834887722,6277847115116021595895653429957665582399825586669024056364,411048357058066173695497262,166173297343346817027320409715485774895,2535573240645593299669373326385,2535534551182082530044854178866,2535592586705838537851002164279,10170294133399294109311005329875657360950989910,309522645611320888891642968,85080734133502651064185549435918652529,277153449070441320806481346283101099125,2535573237251068093545686013049,28272802101705035978496579027953125039762732927683530900525321058992395388,2535592580064181894622837904509,85080409565416876133923917786426348677,11419331910365539418917964654320821546968323206,1393961414839543386097941599321532872430727,25151386309447765522154606459917448,28485214011174031922316,1393961417435721528345035381695770283742351,3070237585569438710798272664721,2535534551182082512452668134547,80426731772140226843980076709401564310,25151356591633120091309052928169111,2535573241531253212169137591448,24015403004543045831202720606360730,6277862082354111073932779025968843482451929705360907441309,277153449228916991009379161167478527135,28484961778804815500450,291384330143556117121471653,2535534551182082505855598105766,2535534551182082510253644616871,2416730997464582686614689027240,2535592584786602458074896569513,309518217960342649125508267,307092543226093552830649516,51428246148712593679012153307031919392588049457440498960962738,2387020430027524740010880668851,6277772283674383966042019437247603519615549858663414240436,80427868072397680304756257846635304122,277153449228916991009307096971806905534,24795162489736195118271,82955769024,275660472618516385813927106,766333278136768474681728439113133519401718978721486019,766334374842908404824515788818748769596062560779900100,37783490024808610927814,80426732138609165279380033112810230989,4209129124560900398920000541902,658865095573719212305854200108931993081042,309522350535433726526887123,2337458098201018016701543388372,2228553227175809090344280790230,307100218566825491315856600,3109858921414632362678089487577,421296576692489507762924788818851470259818750133181600427670901980,27599608148458812937438,483583020178604684298753247,317311739751245410837715791247498266083292263993185508,2228552013379490587304383485157,6277802214130541286195194945388457910404711158775767504103,51427412378339949593329162104184273145427476353368005390243048,309522645611320897482626282,51428197159745503911546458145979018445765344014819055325549804,2337497992753065312660327666928,291384773153545293903959282,287759176754973586400646387,287759176754980183470413044,4107742508908418293,51427657673417325735453298297414736885376162892436816145028343,295011108088942715088803064,696982703249649489134464017534816590238974,37045314008291889779968,6277811195058816379226024496457898292931472167962898994433,295012731672674566862411010,2535592584787124932802786137347,4090286880789503892529684616454,2337507670653596706381431477512,295010370201160965587342601,85080409585200949090504828480282989842,309522645467177112707241235,303472260534549017392715029,307094757591989314265683223,421292960738577996979439756153062646732233226960300433961586660632,6277679482703178657105509509643886106271620365135306429723,2387033729982698209565729756444,36455018197933184128286,2931656008246552246138082301215,34831632655242214118689,309522645611320887280112930,2179001774795568621825156584739,29518339723916216669476,2535592586705766480249178592552,914746799889189085788320324952080806712619,309518217906306051203831084,85080409585228759254296400410623382833,295010370201167567220512050,6277823172430511090606125271552784842599596773178883839284,35569087794527936714038,13955308070362652726132898336478519,309522645683378491520423224,3109856503562993133419739551033,308303683537808117436683578,3783299521305176813237878625595,28042438110221288936765,2535609511666448367955760551234,227305653569578170133058883,2476166622032429292946103637318,51427755753132671011058304697649165071953559026984075253912904,421299389398124103295819715978214446277367887453034139687476139340,766334374619884619285597352363191597336002650178983245,9817686570217893435538939128550735,2535609511666448367960056042832,3451287888958547302597750040536295417039310485175892308675142761190741,4248723863004630468084084708694,309522645683378489909810521,2476152119645536931389383808346,5665069925587676673362733793092482113867027824,6277772278558191511528717134867500042755406697473145967985,3783299521305176784648696468850,25231862298595339648673559995782516,33101942368427631102561061720888693,3451261559479265054613591359744362504018199314115259480348891700139384,34481185788402896067952648959595897,285334978570979689565918587,220050179325580277158221180,3451284594534346019175225405653282163285851933751895995907579565184381,696981374102783355926363648201103472465283,51427829339860685622169966101488069240075210140049324253779332,6277865076971099660530369124368144334611471373662665708933,6277862078334847788579676300109922639976622785714692953478,421300192769030600311836789972526980423992708257740442399019505034,2416720116099134423836301366667,2535592586705766442870347634060,2535573237251068091348810634638,309518217906306064357266832,421300192474764516606039013105424286427461100067677103304239093139,2357324384901914691888170341780,2535573237251068091346663150997,272038565550731833475995030,94766929303,3050424501049752422387882268056,2931723701008756825879322170777,2535573237250959980765545141659,309522645467199112336872860,2535534550296422617535426106782,3763604910925408868330158855583,9367738265731277411833979673708073549715410738048250156449,291386101481408735602808227,290175255597023407560463780,62276107467147748232643990811998510291053158996045869745509803,20284846164662158320711406885377452,6277862078700446227156416199615427499308604390445050893742,36602375944750834128307,34093618750726335108533,51427927434541808556203906054230451237367092077910074244601272,220049884916230249637975482,84415389364675969903850071763343513020,2535602259293131190786664994238,10304702164990592849198520632841668,454574999820996384031806918,167500902667128020416826783050263827913,2535573237251068093545686472138,2535573237251032038360120006091,51428123608940468795209726350085748150413536974046490023826894,4143813095423579599,309522645611314290210870736,6277772283674250145237274641303708059063932811769504208337,3050424501049698372587767829972,18243686561005654557808087485114705637470836185,24989077562165678022353925388408282,309521760167550372834743772,555407955725550533873889756378362844354014,6277790243337075786542078163034004940245005270674711123423,421297380529373433925429958329201765564617125021375162530571621859,6277847119135507894145259332783017197619985107782060086757,309521759789204022328333799,51427633132527814283523708940406720722731622107272794701436397,6277862084547166471091155791142789742554335645183698671086,23204334450932379557535878146889200,74445774203715787254945616538280203761,51428270734498338232903632215046978165551733437370771650778615,493260478438632557954405881,27599482034482358162938,2416716488878863553430177355260,4129890079943263992403891164669,2535609513438380730910772794878,696982703330798934589699265315005591983615]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10458698301134644722662654601402270297047377074148977812542088597418217332428461407662154714129354667882365831647195085235982342118448245946199368151867176050781071838211229316198228815264368503951190105439063323670989320412980634221259056015143313089809415549070232391548868198416425774327917545106953272652073911197002059040666561806045876698382612968922942040967837206433501781456823539428061190546767636906041406592940301229165850497442765962179314913856628829601916195930560331332322850165308078916637278921046651781150618483486152487045769968830112416802195368740018097568162817976456743857192772007274975486034746743085319163317151385939488877309240995060371634473399323393347092771307980435707121030038638283320703965789543070342577050184109003446134480802130126772840834784512159242022716573920990122318267426614622805251367006567887058081327937267772637312098039239722190135902400518500189831392782576079903568177858883665741986216621519462217415503538603237574297992411707197342514294228140765959054231297521170998345467550941655203019562245030353946483167430469724219536456412758576196977451227666621326379543333343659233192200999830982667613396210330380057113135175814631121511591186246973102858098340543716222985959324000694068708487469467730965076666420097579672183102198406125545312068334562814261461857792215555222554104043371408564817529893868321262807729414910473062045286839829793118574688205035006471645852706523220334917312553724467173740952197999532848851020593735335917128363587981419637910567553580256682776603454911159168016770760535809769081334343367318000889855830140119408231049834526631625731590260453497508045609838638276461611375507010657076871238133440914665168230961107555654452303269519416806041267368497163645813763661188750579221054258302312107524172922893189082211516444924157097126774055678130407765427852848222523267646462648660621856675077926887402991881961530499402117344296391981933092394109328447361147280190117163386031853726015794654397545511551860191840495304068553467892426289342094468614676498145370052832765965437854084621350074304630055634820912623476408366586833138219285444106826184247729662570268048066861588483308012092112814380901839714076159672758773085575272475922873528822536787509771671561760940380835720543739521230298074938550420529343679346661847899483374668383835190091767981852046460015843022676573499825154228213398088553272607888627005298036018075858462240403571452722787174915856374595845549429318664832156598249841999020982065920906841287777719120750180520432484874219779986030235020702880380973940992466587060662378980014943899137180091247225793346111477528329223006111265838324739066243163386903302275572123727479847969702642116687245198912012172132480031058150350911732004945854097864302165688440389360882174177126174942474875943519055563612720064800343343295437914804856051788527801416848230234056712992683883043500209004352081178926586991021574182912613058888365509631713832182165608380611694291270342218468773743220822004962337713017069105093224810312560275934771544926588581175042686394632557933862799087042246278237151720802932074547756865766017726403210189204495534362797654959607381790074452840702432249029726179919964908870519627576034783467926701780428231503982114708194916193237615962634074384921695763115048582229492473420915432085195493004914168178363109826789408194807544867694971931455105260936605759011545839826903930037100528094111665875027226205009902390743312213155605189398689797142106060502361858773084655581804354873099969252335130787755836135942827727704058741805251083973345521842437665380350429667299568234596436390297807773460169921805991178830061410751533513827131937911312198114655777087845318996)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [374785156793719442013099521,6277847120962206420508436360342957825248895536191612786184,3070240004454149668973682398729,93547300874077380442434296701963255657636484748811,51426750325299422413816673858571608903041316411759018823259661,27599554059083795338768,2188940345103552745353074447890,308304569143664240955299351,421296576079449385414702018447768485810276247319887832107472786970,231611788816937753890343795236589465827231414679486541960817283484256178673182,6277820180006622497213456148573921374214296753213216790047,299849025120701883803276833,295009779797257610433041955,3451274724922064239971215674040042058407284370860250253354443463857700,295010812923025336249751077,309522645683402684265076262,22716853402798152146275088674100789,3050435381382074904257051629110,3050435381382074908655903446583,4462595629039074310625894534256251,10385851615279612319558610195355301,34348054069161224550889829110235803084904504694438,508976512940646246032119468,309522350535497504375314093,51428221706615112457852241032083776174892452419576895429285552,766318296228415371392298121900860466830439565525128931,3070233959825051595825124316900,6277679482703178657105509347364791356097314357496337798886,44214974365898902536844484252674918008472383723240,2416735833167915194939288622825,2535609513438380717724418381546,309520579395827449620633323,421299188653489170298934625337388454869997886103124402668685367020,3050387024349290319090063021805,2476167837747515523384649160431,297428369414349415783274225,3070244839271966386558696986354,10304612959555172107361790160672499,28272977354519998116833667482243846845724781287876153620288702614655604468,2476169039441184532649277724406,302264220284781517201020663,33507709348337608305975320458008312,51428246235520676349786707033389454882169223850080539415811836,34979170576848733148925,309522350373304133230171904,91545704193,302267762492004611255801602,2387033729982914386746694342406,30992779768966032055331598674663175,6277862084181568048861926884625445015481036328111088998152,4413800345921787661,1198400919546586452236937336594,3451282953449383319006736645304671252770539335604812634977604933654292,170161387176995477069626962895728023320,3070166259093691409269766526745,36159095574643086366493,284125314881608709078587175,24014927624686742370886763183380265,357850307612056555664676651,272040779520321841877620525,309522350427347330101253935,67797524626382444011397843746247808817,51428246199602811619989925613083887255659219850499762219783987,2327604145616478826740408555317,264782501767774641478080311,2268154009510857614275298367289,6277859091757099336641624985294360756812872378887288788795,51428246235519579866746785679710831853973194275442013370718014,51428246187627267203700507101322893736381996787439050962638656,3070196483124643542324197758801,6277823169507195605511540006451144238054693414894694700890,51427927434535596371358528885057862440509784171747198968928093,27585225986602111447124855753578335,34387757689040325973856,307094018911426702231246713,30507259758094297918360070739728257,6277862073949227675984193570268380369738736655518418737026,3723878398533602450560311924611,19554471362787401401801764527085445,33832128924828120125821589575047046,2535609513438380711118757664647,226094366260204621716723594,13630789516704225927292148277974924,2535602256193681843239114413966,58491062406781639478676247560183125905,51428270719526714478825851396267347338077622927982560477058962,28272923437921690643135999800309147640028545112397028081515147674256807832,766333278315266993073775919511109704284478482706470812,2179001770811017847711100737440,85080734083975374691255843334925359009,22717170333583424771511195684870051,247857539806734889492551590,2386996253282290156061313079208,555392667169343382335576779598782557099946,3882326258719940343936451811244,1862054061462415769924861597614,5709682301696517132684382637595283649372755892,30698553024673011177398,37635663597914204379064,25069612924076629232932020250253242,3060255481682175350000681490363,6277799224630012708612099629437756317503493970562485983164,307104349556640688754137022,307104350637504599325022144,307104349412525500678019010,307104349916928658944432067,2535592580064181925415606458309,3549205980934084550,766332913162843334261869659939968651084922785596053448,51652612997558112589769,6277823172430511090606125271552784842599813073504346445770,37783526058003408852939,35126834603619243169740,37635411574486292731853,766340220983305772386174997207081463940868695282554830,309522645467177113512548303,33208084958790971987922,6277679482703178657105509347275653628639668904557727324115,47815762257045511870420,442483380261466868974720981,308303831273890294772242390,276876482798848542256011223,454574999820961199659194328,309513495017311066246387673,302264220284781502705276890,2535607091896852204378498439131,2535609509748077056287077996508,309522350535453506997753821,309522645611327484350404574,309522645521233511772428255,459410703171527889005484002,308311652801468337530279908,6277847119134615749998454895045762053756454567699845355497,301055737187024657055356906,454574999820965605759784939,251485055405562098671163372,411053227052551430178740207,51428246187625805122243801036608438844347775575832909982341104,6277775275366986593659880885518700075697022105713152235505,6277679482703178711557999701216833612490208503382815414258,6277865077701449065781582012528126414704154445504490903539,2535602257226753569969767323636,6277787247623024199083861242862732582532963689520254294005,51427755753133768386160706417825060590494890458382386517645302,421299188408244985333878057344571026973032940650230408178228926455,3050424504739029172934121658360,4090256657200985375872209491963,10304335654941447557899518831368188,19797969280835568923860868998010877,10142403270453049909069244167624702,10385831803404904617226887637538815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50437139741060426861225075760678343002587592350621900893245776837785212089370354805086730944461574844004490964103735388571498210632466796741851324447288858975801571516625676437349299735382569420557675748144099251269456026914895875820604038410151120560282620349622658428622513215506369535718905836124012671437548561917108575327163399825437708855518969042463439432741651911638657283681015053327494773515374776730154533359244035317876802095926952506568705069002794028796079105035741322403001829297439477282872596899093047661322370883913815035500234140824163481438066748261154576318752891164881639362443997375440563540711708847335560174159806046583874854329659509643278964722075723920264987358000393760761016330516186244961825845071301521822683184739192348678265766563587497203645787080838762842593361383896273865001260818477647962049214684237113940377220746041253344051117323346011539707690726789150300742244337165241692303128928205676568527363057717227710226338960182082423517526356811787836041314595037006556127084241578406765766210498450422347555857684755880178143328191210399923239170018143976914421660914188813776695641290686896630262580983688716933472622091103180099645838516284390878303422279580992986990616152308839600958099421058152020950821770447354740942427048664970185263401208133470597976751633493392662799596794950668358824693348027352241780161099694979068096224316504991570786821086752283823757024927632034037660952584155124148465600856663262660751730443530911415785869161924679555443503566967975243704699125239355259203927262003830763796248571444940445178918265256312446952593943541539034757208381753964676110607973215478703382955609607149284950519948711220861766101654005669927048073322141635780483613677043171199242346946113934813405306857796785354334702969339449462052211187993057812422153537567821003389594188504774445996779992028976456146477640663347230436330503701274559673546639110753831121576061114461288587309288552694676127713115929174134701809846106593536981593723030614437819670351286932919286355543801785856765691722649973076528047567571911850418299469655069581779451771616706852767865652161679612105439786820053164216295917514892864727487953189855231549554855907866148197663807943724589545707117406628692418927060610957336434840114818978065487871287438476847424421693400597937705707247703447363692893511765863583356429857197870471049206019384280983546024811362227374445774226826330318989335494220814327625541039890035243077542426524296307927597789733729773315936740174873758648463620170327042118013382262002478063382651671944364453234159104742077446574715201402538142702577138553563028794990771184552612901883027985793877857423919950517402683088678017363343399294152292112305641617003735644836344449841353949479947982891789241533095161585163498682561573980720763632918067893273580824441859153410256810550013357216096619625425613680603287533324286244284667830286199931957358143020431459970224475909931182708847381017668135559809709079769038335303249245431720187082296615315285902501835175319552832689484953635835670711015694134619651602953022736543321735652043516601507782416268875928752144562462201300193729252125439658198599796055045999487689787616209003330573172934620901926233598168125172621531761511346936734105512888127983363388945389261680755105319816558978158639615181695969747528123615167078354456736748055172102744474546029683700197982020037872202907781678452814272304524395191703452940478332561853844326767255676949541106280490988733322)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10385792168764086267347447485274112,33831970449157917228006705197619202,10385792185696870026159227760056323,10385792185693475230774514389129221,9087618921352024811390322480584711,85080409565416877166995646704291878920,80427868112026271033429461185101338633,421299791132635168774139403797311578209552118069530375733963528202,421296577084871222486966035312325904388580835590051189954260113419,77102688553871819059429653044181702672,1241490983080968519200789682732888321464337,9244375313765968602896380110397918853172734368122965006354,1198451699891823006217954695190,257528060955965180505430046,696982703573979861394791368157268372232223,1862087911680566927916634642464,2169128477774349893546155841569,3451291179766721048875208294660391153424133019260640644731899961808931,309522350283243140362934308,372373504827760416759912486,51428221706615112457863130732845001241068588926514953507444776,249913362567718171992340805548128901161,2535607095586705494857716996138,2535607095586795520659501717547,2505862675570295097027421444143,281713808976379604833343537,279289906552890390252820530,1743228743095197694121862142004,6277787250912339585162775142169778051070236729536029268022,3070244840157428127491186432055,2535592584787124932802786138168,17526071947304213062846633768163386,251482546378121309394868283,2047298245255517294055790867933787678578748,29517817299764519409725,766340221607590508382427295108232017852762455627143231,212796772756690750714386496,51428221703620860978365107166701218457216026694627059014441025,309521759915322405422929986,430393531643407235837728836,421296977813951468503468032363097420411979594974951554796393732165,421296577084850274418890403766868885215033403064091295457605982279,51427755732171083554632377607600856519500319237567052573448265,309522349994986372710897739,309522350085058365258307661,2416740668871193653455987447886,374785747035486605189781584,28272842546561550253826240601125562747156788954773036041822387510877493331,3080127808732633588212000036948,31288920899224704030806,6277859089198757820243602544822310916831455833367992735832,37783489987422799665243,265992165457110434103040095,299849025319003227543574624,299849023337186274900973665,6277820174525411407183632296280658319090522945779695753314,31803828511904716340441233947301988,170161873974571342889170101392723286117,309522645611292308568741990,309522350535486500937537640,10385792183276066169276841876658283,379621450331966117467986028,3060341318957683344359503992941,2525681805457057358504417728624,18199259295180862886298241711057086235334219891,309522350283243135798515828,421299188408250972740710792721101177918871371082691183619874363509,37272306354354142867972021413906551431710042626167,2387033729982698209564119111800,1197934844983480790348695737090046016690301,307103760846097396469373061,206045106664269076258382176953601366181,6277802208284534742319424943484758729016696425368503326932,51426750322304440094275225310505934574798119889433347814201637,11419359132954649645644166842260891786605369645,32322569069099636365614,2337458098201018029895682922799,2387033729982662174168150743344,28272923426401551632179843925152150305904315204906068262056961803833186613,2052668318163444066229437635533237417285946,2258205755103839591112614517052,6277679482703178722445706214661368966649854830544629930301,4090308651047680876847916095806,5709682301696517132684382194459074923416295744,275666375576688145007286594,275668146464145609403308356,33832128924828120053757395245603141,3080120554292272171703679064390,116070898748993955215153480,291385954105731089848113483,2535609513438380717723344640332,2535592584787088904016773519693,51428123608937181843925877006792019236235122360649617333688655,10304612989779055503567645051754832,227305653569578170133158225,10304335691209517672548142758533458,3451269787805692415069363666253018347150649502176402053212016429373779,3080149578991026745310465464660,3050424501049698372592063322454,25151445730569651220407800007072087,20122061929921252018739046788340057,2535534550886916610472092866906,766318296228415363416199871493608733527739517687404894,83492837727,421300393955117050413429612229111035794924098516004057065924729190,1165253116169937906556505916370921969883525,421297581200373743307420622929059765933689790959652591475987159492,766338759793682851015412557593826210631930527237904850,36159095574647381858773,766338757518974170334264381325765285389107434629732857,51428270743478168686808573303847924736446924958732510858418687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1780206332082911855253863406540714607693320105557143669401682361801899158487530861324473048921971897208123100535365873035218845246007256825840834749488062314328172008024962891873723693017672511974104754245839522785214105063707214085671907513386031538289416912805779389188753663059248190203313030023199925658989943001421764506522437409436917087586338355743858664010423675208064068777814095011356384982458063545087285767221184775817928039693314484482319524714467513973698890504896617146839621886808447315080327465199021992784707410500123284994281741947818455599112854720727620432484687465167349905967240524045459645769716941464835401557776621036429816931745271069555769177831915806198274206826618984774538520288526488930588876467579339506895160294244055488560265316630037983607901157119945731220479609209386611490867427021950699371252168513898426796275468669722439350603207516743825259124381368466955755936428570919418088376726650449999297202678515570110134141046290004831631137937937850099231038618722520419974104195656244371469784858199071281302190820510826346554989605551458447478397438053633135600123832417261026316064520974189763863890986640758502909659588804212450839900416848211834408832194145996815549349509218169160050906107751827868542496348521260465842780269735251342427393808716548877568372922457434705119765138258857716383007493853819218265881371922729753980232252295761613164648059704528118040940075277476848251235003779723562165477499332549300977533101594450015988281297844100687006821312044825593155524596604069407736752218737413702020687611013075978577996366001508072447955022244512243408631644920361704828554950934691185624731755619301612949879281377837727974182774429535875350442400282032464575654337319544797742661510007711145802210218491452350234894047045599800851327899915840907431200395024503682924556524192883024477292568983494604159891215972346278466796761330250065650517599316604601525352352984028490344187377806282093883437371387424541311813100312036624880238526082789303014644044369647106115326837310220542315977875567147558419885676877369696798554242621607229908532194456439433327726029827101376040201652243828960880637746987540554318899613221065417380799531919228791839687775835839430412136410310896955788542932237037019603294696428395699277284510855568447830355183561659886844447511478649749843597610350827697920561478746985243191940078947953359449529970815431933862688924624231684848555177171557929251279475445415872522882836896980398276692235279151021913931752023739587121379359244335814157361829373613582229019929274942374615006299742698891315499701944456403073507218869447723380875992913476060848250521457471693110423647611362821910217180610471118626467858297207009169076371989651633671763294640644265387320361939316349884019280347847097576082764518422793324812198298812705767156738695383115077108050937234851211411544889222258006487017719703530079122997500597373325734789610549674134748845198313006598538262546778947664159519000668274464405658855627186469820499036117675934717508269738301149949095364290881490863750709553540368236338708185929084975613615155599176632894322085841700752343907882797421941824812992521970218074884340835251066125606440661494222195631803198156457173531597414451865449633533957426825805261670818780586096343589249642677945702203516924350998)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535609512109170225729085282838,10385792160302638583755159471168069,2179035628555584689768965118590,146232605647891251157237260398805654143,2535602251470486610076297370256,309521760167611957567560339,2535607095438789163130358241942,309522350535468915193944727,309522645665370679878851224,2535534550886916592879637895833,37783489919225695214235,2535607087173963251170957302428,309513494963272268764453534,20771713134087657849712969605028512,10385792160301605530045040577780385,2842385291865181458482221226659,2535602259293131190792571591332,2535609505025620501427033479845,309522350427345129734838951,2535592584786602453677386996392,139590177919436654624849254991234444822585609558698,421287938713892725721605443625127344069125566769412048721882258091,421287938713892725721516202526061256196644685608867619078199974572,696982703574227486886433140666165929941677,11419288354222330090437720207336519195690408623,51426750325299422413789449275213601643598561993858516772068021,2228539928253725423486414690999,6277859095046013363744832394292575984947973402744933718719,6277859091757099336641624985294365594139644459875522976449,309522350283199155333405378,421299188653489170299335924412098793274951813899407467553817500357,51428123573018221478533825330746061414644667038996146941205190,2179039251644037018878027897543,3050406366572054293003138374345,28272923426401551852883156187274421640888189943052650692694830029632576202,6277811196886094801187613510559265565377308459146883242699,291384329783294536016403152,186764728412490822348797029350302685906,3367314186239072009213235206867,1862055270388235384555915582164,85080896392761338715454327031082392278,2337458099824367543776212196055,33507630127427615887603180897868504,2693850619857224027070871640794,3070244840157428127488770415323,3050406367162404153156858845916,309522350283243135798516445,275661946304400851691805406,3723878398533872686337485445856,421287938640317968867173007955169420372882008550505437278884731617,45749042318667342387939,2773169452988929417928004311783,2931723701008756825879321254632,295010370147117773816503018,2535592586705838537842411215595,3451282952444850848994215490050004985142076317732746969496259929709298,3451222059133400078620390285502432716445370993189272218369725944699637,3723878398533530359980925164278,3525783811222792113366019250938,1109328481019049873395005070075,2535609505025620477231066159868,84414172380485669546492501320161434366,28042221911050895465216,1393961414839543386097941599321532872497922,1393961414839523571803462895584387024263939,421300192867143245482279821283205339406357562559452992158618229508,3451190793341484800959881281146991755070065543422935443505264172604165,3451190793341484800959881281146986437671136213426460926413494605191942,187506402908060441289996506490492061589184235737040927125174407766056087567226801391606535,9637098279260937556720701900498674825062876773434941119240,9539018564645520669785767690761055037311277469615190579977,9931337423107188217525504529711534188317674684894192737034,10004897209068750882726705187014813108989008318320763869963,9710658065222500221921902557801953745734210406861512252172,9539018564645520669785767690761119117168911625176948808461,9637098279260937556720701900498738904920510928996699347726,10029417137722605104460438739449153976069273988713943276303,1263109528548140241209711737358204456823672872116136329481269562481088463024850015787229420304,28272154979053443489463352936813321308277601428525260408902724406326008593,28272154979053443489463347455156238129954822878499237575272378424307194642,3451190793341484800959881281168772485009036788997594358163814670801683,5513815960262711091774827874784824868310092638638939550387748053654293,51426750322304439558981080073058690281717898613858671686720280,3451190793341484800959881281168780461350666224899123333250354732276505,28272154979053443489463347455156112886103347547805644170127372538511399707,1897312203476220387866081217352822064329851369765007293224682836182983690755906356,28272154979053443489463352936233447473313805071028908377263486796464069430,421296174344929339007973378671500673262659822654478805836715531063,1802649865276115912289163090744,28272154979053443489463347455156156457532435379455500020362807609745677114,3060305056791571720208559119164,3090490883059083029273328131666191800081032598206231856623081003648028567769652035,3090490883059083029273328131666191799902626636617986871490795257466841675721808714,3050464403865887000379123702603,3451190793341484800959881682614861142045153323096220533141814951222092,32765309057824266591055,15542781570877197417398940547043497884826529576411174391728472508811409676519216454480,307102579966246305322769234,3723877189608089100496201882451,1897363772552076332032156099396973880216666814322102549677844241096697335923481434,421293763937871931816121359666605367772008646614531972465937488733,3451291176552526201284727638693923114431123882001366267680942829476703,372361697218184384223157088,28639673590623089599476208868399969,642511599809138600658772494793726065515362,31732093114755835894627,421287938640317968867173007951181736365715383714505757644900408165,4040782583748739252703300098919,2416724952245188803124068260712,162184315222353895374032518914072779625,3451291179967637466997048213161229673335399409448935578191786407238506,950852806093569372071737760621,2535592584787124941610959248238,150907894869629232363822154123395178905048761047923,3070215825937757376390993779573,274490611761449387114373338842778409849,304685909207077049893133179,15254085537711094864036728345893757,302264663042668083249224630,2179031998088632935745348803511,6277790243337075895436423667508522652351273711034734877624,631603954388920033909855359428586725710777,28272909954657348124810199631262619818067908311416165663054633598224571322,3451256618947463333651234212675912108960191123719206558523254768016319,51428270716537943630478707087437808293598033544026232714566603,28272909954657348026751439661347787450022724672559134430326386664003738574,275660767766421565703625680,6277847115116021595895653429957665582399429208329164299218,26861486124537537534935,2337464144601003520923533876184,2337507670653596706383847398361,2337464144601003534117673409498,102317246523476110492938757676778194543122105965533,36601366995456180788192,475120244689819433395428321,304674101705382885290843107,2535534550739090414517277858799,285334978318753916881771504,1897362867926379165499379352748651307366879700185279436106224889313348833907186687]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 47477829166158482975239179430012886071867252704937825895983376912898452116157481863650759442855717458031505600228623358753828856181587664496525061402070759356872403147639592562691643435145143902384683686523316253819053513770749812758755174749886776100627229138590646115810292232829590929032149094578281055657820846179820630870634704678180399482307665029547142593941896095615750979433293957900072845995308286349508046958946267157914847504507240229385240158741099664484765493931082290285783399293221993856890636564155699052425643602097574898669037132613820809696917329900930135306641543415463881373712462506399433954443042804049350478973362129446629667782086189089333750613530206488038708017997283896411218709398752475709524175810681431733004190180605549958357243117614148023098184326756046119925976351031501424229087691094130339827868363356736883179844692722655067633297507980020078205883078870789189533055729621647541113879409139278074315418625523207032151744215087640067637853237614730515973403633637623867915324707514441271936478532275494739711940291684221150018420418041629384646025780956342206380022535983364037808015814922145700566401275400998655005569630636391431493009481017274139254323149216700306963642498585936779275112023462362719687758865604523580131869038634729202914761221749749445282416007256091391987287302589910273352047632354714833183572754105316763144438738880716152334449192028292250133871595366235111332672823472603422787482920919056754794358360371793753057962392822034152621069828148619442402080598501686455109989246986160770751063335345457514188902981950458042235486042936649880169909473194155262904535543581347420045368776869070554653038159066970971498020935207251544908602825050620832859304243954270970631045433048591305948174984147133006065583991975959797587429854486014091873104539956086828100813103651908854858184342883732475476597959124315271150365414406052674450123157331942687198516486404176588843701467991951496531391135826980518701517007179264566761747139463713512931318958627363505643281270204102115801239437900730241773812583478932848769197996902752873877647429997470722213076881545657895544335937582076902235838224675652896671167088809247259260201560954205986191756490241010597507588514979323958484018230178434459620631419683029408481238680332495918080645899483017588158991120751641860797924452438653891022590146914998281873238269870481472734979307308638702052627826814421122736552505609317910542001049868552785564520834210730055432084155978338716675893097635427698427858118010042503806653772993870864109957211578664438881615068239581792211145038443280088892617099164461608776208216892348097226610120831684201416709146212140844706102077405690979620038590958403930486021955654503932106781470900400234819566501838509265407023539194806833711026637505186568382228327516453642621709323049766957696529287503476131622488411716855349769166802792003713867858438898561576568925420493343028564136675193868806817140764842288372115779531457669216514717229856832378891138513353897677815911918156178826180081182466060147578151878486077475932223420664321548107703855951755282743635588999128246781804116101562652559280046188337298826264766235153649225596110008834319931464000783371226435684817492382189056353204961613750003486278559349305801530424963124594436116024354981223294006312209210382233221792814759335567916488386084365875543206916344684780424518579626300519585417196473245)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421299188408253965896554662804645332774522559832313702922853948423,3525793483219698919139366247538,231605493588405809065683742354101404425148054320835158347832836815130735025271,30992789678531565876379096182627448,4107749086650342522,6277679482703178657107503595026467844601698328354923879547,275659882034475649077091453,2337507670653596726175056698498,2535592586410618588263966284931,421297581470200721959053001899372869953092848861842269694584036484,1393958760278249887178221021078019966639238,1897312203476220387866081536141833060947607117133655166741216139027711908810792083,3451269787403884332248591329437612361925042768406681255045086479522967,51428123614923492773429818309319073695567372348206115506756764,30830500685095894815801069962927262,2535592584787088897419703753891,2337507665930563710560560651429,374793864665728548914568361,85080896402656396549126187409244200108,231605493588405809065683787253624401701381374067398589742135105062841346038958,16530282385046878002353,307094019668183173308259506,206044457409234731477950880714941275315,51428270719527079854246073157738298954593949640064478725151936,2476109802076023415819180612802,51427804697197314911619670283732021011237307918899184257080517,421299188530865581787238786230019019532696906312309854096934182086,278652986882271148681457146029360760889857038284692114231689346698076657753287,36749967916137334840520,499298908349729660140625097,305891439870876066513067210,6277847120231589580557358033055666410673232661645886889163,2535609513881066546688106077388,2535592584786602458078922710221,285334092911086967051558094,2535609513290716706329354673359,454574852247034997724978384,1267796893239991584389442706641,3070237586602492414321707228370,6277679482703178684333416505498561559892003121056353492179,2228549596708515042955090205908,15416433952269241792575318232866005,673073237336756725070169418308694117304842406869810605090591153366,10385831787685474004658636735683799,3451190793341484800959881281146991755069877365656188967329444288306392,84415795567515961472821514555293179097,85080896392761338567880387636350819546,17039816640556232254009918674562183241630751963,377257187873423221346841812946071231041365729850850764754757926882805832424668,377257187873423221346841812946071409447327318095835897040504108069697880267997,12489898257260267394153936120323303738756766942,6277847117308541726168604623561076246094878522683944213728,14168810935221840747746,871576285513700948363704835300,4090226434055945436083524836582,51427731200269808242767169529410919454065886462686637380213992,10385831803403871311273408169549034,10304702135972683325216325318253804,231605493588405809065683787256912825024982580250022515863527521691950651743472,34015257187777239829279436770983796292815925727420631601372983153135918322,421299188530865580324309868535979360270562473191365418707869637877,111663427720802332284543765438376746232,2535592584786602444880757038329,1911606724244071301171686972669,2535592580064145890018564513023,2535592580064181927614629715200,275661948358044484017233154,421296175007060208517362414004076065763469635209458436935486151939,2079890242497492868238740423608431816187140,84414172420100960024646239719670455558,2416735833167861145132461104392,3525783811222792113367361428745,76734430544409790058003468433990717315016251138179983305022731,249914985616113687513409904506409000205,1263109528548140241209711737358203251423902420757137139509401994891962935085443265030955769104,307103760846097399959526675,37488252021224001936662,25231872200905842596323598260542743,149555918778703749344625641970375335197,2179007819572727036320462282016,766333277378483244247019442452846949013231112786681121,3451291179967588421155256809061518673099730980004369519693915787500834,3451291179766794608661169857325592354081436234101454344209764774714659,93544713895070235765681198874524881172669027196202,290166991869980946915302700,51427755690266908698289157773064015254176094527976247152483630,1938474340153056685617284850987632383630640,309522350535431527503633713,309522350427358332196887859,51428221703620497431709443506298207463719182923353259666447669,291384920349360462299766070,766338759124660495059493813816854317122143918463786297,265991427100954327108984122,36601619232219685625149,299849024291916392299142463,51428123617919936282338271960577007046825092907896442977656129,6277823172430288083154139965321369485417086589889286643019,3451269786198582719338636187538391106076966658954482878645753211133263,766340951912508604738559369443657999845537683097394513,1285060426521840917223159052494453521685850,295011107998866309462498651,766334374129192001667733353031172147786444722618637660,207960036136065215682190686,220049884916252242286615907,2535573241235889101223127457127,299840464822645351274388842,207957674394377424649624939,166173459780896683451999504693614681452,309521760131525973862292846,290169058193547578536795504,147559724025512351499067132704340122994,299849024292039552365534579,15416493386689754300513593473178998,307103759801262286407671160,28883300214535330769785480974343545,308304569143664237196778874,51428270743479264813052908358611336693766878680964672473406843,2535609513438434789498658200956,270826244305052601908141437,51428123584991573820952882154036366317658662389932389310012801,51428123576011376831787514507227207952047614663251496789220738,299849023751484437014683012,6277859095045790094952001121926086843516559257708745072007,93544713895070235765631670392325130755951931301259,309522645683363088960822669,307103759801255671084260750,285340734711836588003958159,6277679482703178657105509347275657255121619425550920064400,93546854799279725162112087009937310556617293831573,37783526007417282207127,309522350535479910310223266,301058836564314606005329315,2416744297419774144186211933604,307104351142116666948197797,265992165457110434098879910,20771653671852700662401632290610599,6277865078065843209655141938001988439899643449833751453096,51428270719517945469012755014499525924389472871191629146758572,3723878398533872699523302989229,51426750322304440094313340923771874583339103654497828566605237,51427927392623747962331619674509018618555814174132504880356793,28272802098412620572392068753125970514928861701493880572951734844548062653,1393961418733795740560005169843803675139518,309522350373271147880816064,3723877189607710771740029984193,6277859087370631790284080221097859135855545880166257794514,302259497341767516307955155,51428221688650699707184667245744971465512683365504349961067991,166173297392874088971662289904080100825,32912919032622482005466,6277820174525411450745756788141813763830539828817288371675,51427755732171083554632377607600856521918613598654079952100828,51428246232530077018575905276846453068934404868646862566333921,766339488269792835785317745844429471572221357874093541,208891302503506930458107124996526913117583723145663919422908600526141638515882078595849727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 634943604244599338562963448013130569047468505067658086903601756505644961427314736747729065011065020167808914077662835618763408683636213195869734612346505308000268383543333715270076943794005126983586746537905012683378575833776205940120286037814497890755826984092393453134636450258390957735187791970863908897201666976565111070194237188519094697529702215936415923838602430755000969855753813273381030997212314758648348552239107512327724695685215934857882682385215925966683157589515741615349357263721195485988672587880072896747971388869699777533431820072075348585509647898888441877524703966673914394145125631903801226043061635611914785303957787778380630246488112569008495198331374812562902976921448718647456203170375321867871444763750019397078406702540493507066501005005948480019906014298880148275521128326003899943749302996604771268536077561331827156666438733728625703515975715985142519180474318466269094315900201928182061758684650104953055268420710496175944070759235568350929289696548669387478558553916048740846352547388227459805983367061971280612699193658296862045603023384729715599590116356126012796013086704450976355430816155052386274502381873886988830258224772715691788995328303145886726147382087296512586551038865391675920288135850056714772922272697428600461438432302603820450297986873855998965295371078269754580141360349687025762521388294130977058374994859567878567176280808465443678784948436751078858006533998572131057038145164166599721235969929850018157718490551892635928760568331309966803954599973535549592289397559027229305179775373949895268107813183770725312350790404428739048279435148763314828105272509731695206765232792706784508276270003313465414468303844859910515397743322360403128086612109987121616107546000027925164421296631978665515089588354049007747287593386109172733742296302454426764610870063781695816063211071679584840678070054140998789337381513960059913458109976374317998391139265050462356228899300433308074477097790074864835924650600674104946514180861365783088604460307943718626668638041498819109679163887629024893085712318295695507537232126639527040049496840556847935938975982565592081225721780116107965456916183108526641169874666336657217918117806522490316442637413451047012253634135234761335573717042321368002156817384706971580526833961897149431906136078031644151602480014085966100044901594452251289210837164228539980977612037731080170137527957682438777235105726484562119967616222558316327273588430949128084860689297697993288312539508290983919391769036400153942173312233212856718079101662381393898722753201742628217660952298908603584844301995510423261974498600912243801549386577722260805420824536993324376166163853657469398920401825068479198561370126592122379775672768205094519905377038898420113238476836523878330739005529649074816659602824708944343019331723742933624107461628061132710920881573290435120155040022714385546953434850288511798206737933803325741349849669128249751155062584418123395487262915873938310418394806048771166265444793798968404224910997607614786168449182308133866415209033664692652665515888303599291202804212427688227029514318868180255288963160670473772765398968278494262345986981000085536105175690574073546758715753113637588227788802100117597173157428698460730898164219109886303931100408229267988160939576777207425110555601257212275236113576704806167198419204864079782551541297010612175326276218340824760438783485854792320068004615381263862190814155549801813900232959068134969666773631678202751196930403737891325570227408575298803707565865680129270008741214031857257778204633088655942464653230608)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10170103604520322934829386466227830582884572690,766339488269792835786291390639506022325062228275240508,278652986882271148681555258680377478095769923238971088478270582838991436652109,6277802215958667316154717837079809387214958187495032233550,6277679482703178678887568919960206880657450825726781955663,19797969280834093634738913020616274,1897355630921327616378280966873024289084927318224946190970811685881230100113268308,261159413982044247963115094,3090490883059083029273328131702114414646472993407936403479356645910817023205776994,19797890041791246993900453969010275,3723877190198438969443599294053,6277769289787967568915748693065713909027279126031605571174,766334374842892071270903583772502527362704256773004903,2535592584787088871020418604648,295009337021345648611597929,227305653569562776970370666,766333278136817475342565054256709571973154953502269036,3109856503562993133414639050350,205412468221807174680299261373356341870178822003478812851818957894964317385451856903052914,51428221679669773260856199835796577017265258659760464320667251,30830530399284500837738257286864501,10304702164989264791711600574504569,6277859089198936269761333755687566525889586771526371647099,766333278315266993073775919512318630104093111881178762,102674415291250860762730781932297049032280563654325,936568738735755154602424274984229600730814,3080108465919231488579311443647,23204007592447390921342438517284609,6277859095045923899425186634525592528393828591110502883077,2535607095586705448666953326342,309518217960358054099689224,421300393955060173519897241581296158854830851035997893796526694154,93547479394373843972854757548730185108981942722315,2535607091896960308352077569804,2535607091896852204368834633486,51427633138521432721225193793590772287196098793201166594744082,3451291181574771643742486103031311140845778995308600875974952740069181,6277847113288743005146034243611559904992752849430605340520,6277847113288743005146034243611559904844368119163213488009,28272909951362521943738590991586937963325807783526640512891830009193963519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 45279285451623441238405345934300969528780189243664523416387426424587235233120252354804091358756008067206300123156686222985278997545404294618911804292020902418875669577667333447444720501001596970242717271601839295876174314498177345818205874923283295432172455275439201355183901326709998919102906238733238513267947368964712356605024440896381807875390893260209249529954673145694972576468099452102537878081418217499958646546586965037797921369990132781650016673447945465264546645071396572152848780428092226559726592123260271228449280753581818368276533585220307241326529424481626262251307781257722577964564911413943654502581358131849821731204325453736286798209415377388116737121637878970874209682695101999367134554486999855256455187490273041027643515346372323653361776205584550545107489870079197205392039473659611974516663305286668214747730066901987081484753650775963716432951620750018635153011428226385630513649415082177322187047029148744609880746450426873373138029609844570461094145503411438009363437727512363093978518665931697306286302671253731455104503607746071871076055807392010300584443593376256646363294672363629021518215164744420766235646359297943619525064583509504946185936487688018194948212206086304027955722339863277352485929105274707794504562433806237536973385443141212928185427184925752240147616192216930344818082275264032016186551566158030164034751695795839692122235575238762782130487412125389161712109856440141139190735659535559452196902062233919999054076035177319295836075114136031920921544825853861659656161942505436062312762604292139963440991144573067779754988623775079784028618891688535609407610892623317391331100042049446097172699176524100531220542432496149443999940272223991643466864332849587516125339932209666975409517515706292902559791661185777345231400989608401836268875827762372748380779614052629454171240041882251752956581764933337261635855112024042073550223881144886628313265062369232396988826958473687498856341062422550973207885013302667340265716473080444264641745038222171995297147579608692468236525019394387813898188327744433487065380665947222835317959693996892895043439895019948828353493904270644982169731161654514887550657487811877920581412083055449967488801227261348011077616531357272855452946179763281346907899309333651152841828925915675964057293875952412789386446003297738844490201812520735981099433616501383741878061723625939924415879298119212240252270578046232258339550974462670208768683793147913323808126839133572596951702780996135567798519092877548977546672815511579858170474326275259447218154546060061741247856033091037768110242879882081002984303825913441820749634526690546794558863068273940091784532234383140184216471001598005576467119500273715658656976836112889287012786770641755487155111481973733319689517623323959664643188639242497303433859004011280311409883001265629418551743309717917808924153072769943001181710885898434184536004420702323724850301716159525934803593137941889036546540982929749917214781902282514771854870025749872)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [469074434423568045751541766,10304335654941447539871924840079370,766338758946254533471248947544948443655302865216741466,2535573237251014023961610461275,51428221688655085639377023756341555350305022481682198678610013,6277859087372059070647881657363066563720149349873596375136,15542781570877197417398940547043509858544068753827189460127354211092129733636922744953,341072160418130930983409645662598087319592915455638925357918934993740292366468,696978715322273208254870365990496103866647,2179031998089119331102979891642,766329988509150184917323106313054955255483012518126011,6277859085909130152953176897226175189477288297166913544636,421299991999854781822183164941552347763105351388318581888336142792,84571392354395230208710597820340598503930436501132751953863166,2535592580064145896616171151871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4973801941844054557904294216199036154504574890733271168755523897798075301766920371044215073169080599320412332763079987333802822009669453927085872994314044997425504601747161151935624362218596343733209232859837789678725109672127018665265554509805214000058461272601444077321763299941129493939331550504095151787101509157667624445082146921323769148680872707016414215885250688577972989880264123389281452362688325801358563367732444950842286480590551180667390942335272463699694644437319595151271895560900925298477141436274773491080240326647176534460995597315071537658323834990467346782543831272176566308181037459710594652398757887393625032361436205777456093584280844496527652100756231697133917275798307950811339522668110938502347317809309034615328918334271269694040848333626532336029838651464391717337806806906449697779544400526551705654641397979081203687276098115585056254606518662291923401755620509117337045049723741609457913985365871853931775820755878889491600672808831760111493205416881321355508429537463543501791332192665665392475355692958437540296493294456992915066876262257634012482756231715130606630134245428410387988522721166133555860484206826321940529801357187099356756341481645665122165443988821605762047408164347242251682802181795525198130528802101335685454363475930140321222808131519726399843580436862699377998291780499974768846407636863066847456840024351907620831738334057719753860528682982071192923612911801421672716317095642405265224567120234240259679873109910347816110784305479507187013972133334139709635302301067772080899822489032908428894745956333023946551927180903569826718117648953991525609155330433008434197496095072904117516986372464051548748052823978249029877760714690518183509797147476422773121111107770073080140775073350888871361975044615965497430135863861323610095409044053944051050552385077418843624927668403365496308096464817162300069599623517667637993390937924663725487910480877286344061058587849971699364705446707603787980664008925819239152026128845002065416503414894233614515682594923596253707866428388084580334119539107359666033944517399202479245793523825938923682816700936950349471182323248297591342381315574693957205232927059028783560565591530285109083855691334215338399444826655636827102580153415884846639219309593724119334235968633692973119014950230090209766557196423592359442284739413691909476424715691597071459279478775395348648970479527595862047563779535354935955053489847171454563017539968250854570097218411273422746480721389004947511672222348346469216195697403575945954725796307479911303915310900363850314375910019378082368181217640503892818872690088583009387171461788779707410101782919763233067731815046645479418568643036341994668324965725633987960902444885828604504656099928581093491608344199321816074429671531560494611824235388780825510277572867004649809392873132614928148076338968897582167436)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24989077542822274558659704872149901,93546141175433372182290418251105341217702006891408,51428221643749350769525735079058514156972522039257746095088530,6277865080991121192997628516967131351407670337524169319315,696982703330798934589404045295049274860437,10385792145795528748373012304929686,766340221161624605072651447421093705223432779421066139,28272990839434265007766096045736912690141767686527887816901128855852819358,249904681042742823795219638687345451937,2535609505025620501427032957858,2535609505025620501427032957859,22717259503954093588206726867985316,309522645665328900048004009,421293362693768419977295130261795962479369471999129380387259032491,377257187873423221346841812951918263484864152766493615748240999729204197270444,51428000925478619121541890932136815604736850370035248245646270,3451282952444360399525805119567800789862547584066144296210224641352657,10884043258167166261410153625189545310506034135,1257898209957062497617536918488,3451269778765562393599997953848005769188974065022729803203106971624418,7672371112377714245967119790801800352744481767,1897361963853293561724682155025082724865947464435031950581998423044031696304317437,1361292982525145257008261856802286228546559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 322529731334012787907558834049442448460088922680100154117974001581064532538471518522427269404572489985698132932922944829844733645073825801286015282887946445286542193691203369748146411442601889923337785284767302757439912217224561613073256417754115131724749412243513686928859615288116475740630202195671789122698166435204252386784878565089450596975727086723210974590471647160142928738007492829599122904669222860345333630312809025984123287268305264193360251314473373348682527374550540440111214244866205303357170530493070552197968222339383490655750403004022844824557637349406456139993812861298928139460890232813763980897111583842152285418852161940625796949174633686230835980027228346151773056682888939250264486140702277919646622738317880064740170725732424364240293184617581683145071940680085714911085385999525785894123180814025024302264633012845622646866290607384268408539381803167880327184030286324659367272975845254484121442368042027467633790072880250679971638320562697192097186183182231146339489261785102071948487274495999596259615310909841318346193390081660301694302113334671584037115637289569795826433847969534186749854837750844004953453303663953295350754151324509937337332402673092535147306774100417106696333109467971716484592280305086356151060002692732149977889002953717651189610658411694241509028739236327356714315843735090615527322501530911201638986674653814819389495170805573552494675752698603298657790836590176571088625620597901101368167678210122122368761844398304929810833129430584507277595985018699993604389963194720198415011681916466341871394745306673676325906574502453734540623776722203212036861416839296517535223043543035568766733514089327247538316173180857785474234230665883412731066269843656328919245588001745176540568548682445814506718463272209337155298125115601017815880925647745117794733298789159514251086848655995038791282742589768634466115703249171277987910448619945285766007973846352148732111957132140554834880327979191537224535246649221560769599690400225609646033295807979910314601352877312729235909725977081414855356150067959047934450621915720333497984610051778625912476366273677126044787044401135018591261904441947724471937047317259603304294292713640244528855040929829656644062277214222065140381969782859278243675289601591111653914482982766440415364258267604165270601958738708823868208757508474193130368735881201828716705769975998875541936415601024653915611078120709609372538097433645396013755697995195401788815171553960104635365492917573214545300188923231176873823042247620154309297760146987961471204687209560475569831529451131059695570744279865970133969592240568555759714880622578758440330162406763571616012816605025424504333787579381222184291170004341673110417146228545993634854372894627686753133488293701205640445876969589310870747254670010959901076345085285487863888033377790725146304431416380120112307517)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766340951912334376178606193596503471360548093520389425,93546274979904563366029267465414977107871042774383,93547390017164489897186344251328609525946341795187,25232407009137734354623906280154603,51427927296840584182739227322459306853849461132161761706124799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 415635430695454249050484604414016673057761416308019317566829640690224665466697894047428196966356589323655200271992595688225895201022735766047875249899519935483582491910268753692846777678766523107871843671489416686479756640593353883058387157755728788200856682757185381937019562730184735262533474191138159838183363962927278530073944140075314247702321943566407752517523253004664809954237405415949228157401147845161551744677463974604751849933265485203741539609372167757949292710669677384685164679309761592269569447997471503423093347154589555132255446302617968952561297572560848763776616667993271273616095362060318582086527112760393352941796597883883665362422390756038939625872841956111890874542867417996927037614483134554998276106383476701705910503221533442242007826409396255749043261465035396432205065905299725916439186903446091183869877580017776396731502274081403363164842518090360094868088054027579654207914240934932490448874883196668071479563598588344363562297981510310843367828172945348482608283264823642356807004566431228369886539924570467114178786474527535316870963703600249297998948435457499406445131683881173981317480390001893152245419406399264430902823077383554425918520595038184327423226698962036640026910948785189082260368973513525874798192936406998806252193653572180945924738203587732831697848123624215433398426978418062135627000353557255169560211998001670518050783485291938056425759732975899596591894906491799693153320015832100485095050130464268626664828133014829354623814973376572046558809248883479951428892226080841832560487040789526619035370448105322255708595570476988782399985961499802174759065592171052691735617062794032697705185663666066264698094825663828176610117551911406095631502731558999480645722791574197646455978375749559371296442666868874686406957926193633314625426500835081349609399159811130626284481092374731094239226883375609338007858652317861936471844769800696691260972115401424918236672469937090587452291863176941754673888808454688507016969069416998816862452607828838952763392442973789943354237468908432940833594285351235769462584047161189915041485636743941656945349518026257552379342546597640645325187146673297172472219485720172606098297941204609696524961478600201206006551177576497181955393407378961359932726709630835457626820656148438521132014347755207496200128527193143542943295623973914439715427630758333168224651635797197861439942299903690675034953188389762384512966378296064794900975000890107349771308391578346864272743968003591245440916148988524736027116724610885425229763650786497972464375165670816838576661693244730107865699981995932687005552833359645430921428052456708271228022996498118657758159631200686843704249490813444888584322946448513897166594411828053025490927212647904317009765330396828890146191358126945248287881688516904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2060145019929785963570591344128,696962762638974779201728949446153438275110,3070159005391055660314035693099,11419032457894315889364171796132158135694927582,3451269787805692415066074975325920605374779941012614004292695824410335,205376111140952779758549567686084011750,2535609512109260299920655525607,85080896155065975120181635654026569450,25070019017977687357384608017164012,528176726389724575761953505603520090121966,249914336420484756701012544137819105007,2535609509748077056289225484016,307104351141907757591439090,3451289536471703619350703576157564981422030113200111156359663325685492,11419370058544647837028720728815864688082331385,11419359132954649645652629322998194190828316444,11419359132954649645652629322998194190828316449,295010370147117773814408994,93544713895070235765631667969160829224666720872231,2535602251470738844640778954536,10304702135973716342882254030087980,11419032457894315889359334764688126311908386684,11419032457894315889359334764688126311908386685,931005871208554281049939748739,93544713895070235765631667967832393435381990926233,6277850094750923488767233330125848299218420267466175686555,11419032457894315889359334764688126311908386716,11419032459223949553157872737567445572784629661,2535602256193645814427327047593,93544713911407112610204308881567102456055496845226,18882432986332544876678469798295297283118066734094425973094107467964019468002585192432,31586166096747414911460831559274686904141249380242558660149141765460568063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 32331446982551126079360083841942590113644020478137405947195427522450290371982707424798404288126098783351055358219517651329433567786962759275158555615839415789137057298483210368694311909116454815448222759072431936842159080327990716374823532659582785004690601217857280542870047094093982791200231290612250554969226739240237810023842420521722897093746204079089589387833495790553989960038335167347138514103842700470404730556050268663765264749822437776295171125442508437414918315300969123066727327089599706879678363658787968201719330009741177619854803927333672428327287920135693621984588482831921196015407895418899554015324292506611542427772547554245571179389286261416962701386399113298883523408685094067993605504118055309710411854113259315411959346524042135826045714007156856959821360190849756838862027903433916636443368276005785885819884630179036223087349672066327599450347605349079047809712156576941731648619755878866262132697910352667820051618371256222947897514614741388885632742565112196039426447070249901704147995570956121960370513931537257239486747399235240164133722371973368296945007519450802349442573472841302985223460166897769355484856726911404004552488978349708752856563403646494353418646309591754944737433662860954683075267848413393052248735948166116209393718004403188839434265501466868274779652624521095461700448337503520756999215995350628425562809801887681864405182296920166424319367634024794024789970285657502999273621617470620091748277600176554834792966520739239155392808420070309378212724549248505771008992470101607535049010843451915126798400486725804545778541005695481858165034658192210907064106172114824689079642910351157435550181341868032196159667152447582404794829639206012418597767280631504117447209200983242261181018793097783807165103908673991075585160487516461624477309664911581136101972336369009963797324153042853307288765902677732451579754165499881688460121333890575094492455888249441257908649459151756395935702295824098501371106126848039759141981488268995289237704564394598217475654629920266394063958325928984734990452494219001438140863556326148719763370231139381281799730409517667128754008357370098320828318567403675736779351113794270855675153721677649212401569975633978302932255939471284257888875204993103003854000340554062158592723587553062829469889458864037934868486225304162106267866370890565398263069568421894133743742181024072815388619360060797554301855455477334352100815228205769305121714862905527674849427682100395414078750730538878585733292833209526539392149897662657976437597133754760105246348769784938338578450001919885488517367783000722664878783803483306211411130866393307297026979362044464986276855270814308505782397036899619766347692300656138511827424599278720265496009790796020400415189664624234095875758458919390376804543504142602016056647705244134487960165739593866888653869420698148830964767288104701030999441460367884802751558125325662783788141230134747423282700867057795576039301250039259025771439394208648024230)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277862078334669251945671067710212189836703726430640810100,11419032457894315889359334468729443454839662801,3723878398533530386368936192210,421300393734365838165849999608430081650979955278634764521157568725,3451190793542474698048105637731347306114322295076342481445762459117784,2535609505025620501424885475668,11419359132954649645652629322998194190828317044,479174069358306724394671279733439860451702,1257849846726135837503725021560,2535609513438434796097339107707,10304464406750605471758573379037564,309522350517454505678580093,93546854799279725162230942556762663307766364776875,766334374619813840553277797171253696154959246613948844,51427804697197680510058237718548728656669880602136478314015149,51427804697197680510058237719035526299034885860767029825776046,51427804697197680510058237719035526299033852536854127429691823,6277805197420624688877427215931360920823802817727560034736,51426750325299422413827564888155072619708877196053200569248177,51427804697197680510058237719035506487157520692311212344879538,766335834515699508528995970569987392397309355677329843,766331450010787515820241270380179637325853925504854452,766335836478393763061583611490627840649606485635377589,93546854799279725162230953438719164038416071797174,766335834515699508528995970578451496664263028454599095,93544713895070235765720812955486649263504332564920,93546587190337342794753247756544974570302951795129,93544713895070235765720821419590916217177109834170,766334373014062177626077707464033971223830004111911355,766334373014062177626077707464032790343978910548896188,766335836478263094632685971120657904800352686642178493,766335836478426430168808021583120324611919935383677374,766334374887553451364542915239652251275993383678912959,6277865060527600554232321613365977635187555774855583771072,11419032459223949553157872737567445572784630209,11419032459223949553157872737567445572784630210,93545249145625430957364751985047555115862476597699,93544713895070235765631667972112686708573737462212,93544713895070235765701009543259071674262025021893,93544713895070235765661391834486610898629346863558,766318296228415371392298121910532168643348169332500935,766318296228415371392622670178379201410047724666366408,11419359132954649645652629322998194190828317129,93544713895070235765631667972703126634120518969802,766322681000963530402732048261510162327503068470847947,11419359132954649645652629322998194190828317132,766331450010787515820241270380180523201915027790899661,766333642263243512174618605621617317934414996792814030,11419032459223949553157872737567445572784630223,3451190793341484836881766656815445536805379848653702489121558152489424,11419032459223949553157872737567445572784630225,3451274723917556313817245164317373841557434691919046295518381212051922,28272802101705035978496579027953125039763057475947750270101230812591958483,421296577084850274418890403766868885254641439101829580749798779348,766335834515715845405840454065913915788532457984633301,6277802214130541286195195513295926812651483029298803517910,51427412378339949593329163433817917122416382665654010696313303,78746241848173226680278586236196713950103295889314391709329880,79750578125835095602492312543909940576679672760428637231393241,9637098279260937556728678161345136623068238184040448010714,9539018564645520669793743951607516835316638880220697471451,9931337423107188217533480790557995986323036095499699628508,10029417137722605104468415000295615774074635399319450167773,93544713895070235765720812955486054658609268533726,766334374619884619285597352371654078073305054401931743,6277823172430511090606125271622109484799578068573234801120,6277823172430511090606125271622109484799794368898697406945,421296576692489507762924788818851875927817863795156163771082615266,51428148107899497023203192492677817723971723451094903796672995,51427804781007857278208198289155383952358314693691395485870564,6277814192599834325215697963729265360875342929911591872997,766318296228426261757997833703799621609209410423761382,766334007638652844900348196156906901711291297224337895,421296577084871222486966035316978202373828041145214514665241324008,766335835942979873659660201861441888976454520581532137,28272154979053443783735432453301277440640866010270838380392557754820471274,6277823172430511090606125271622109484799578066371795495403,3451190793341484836881766656815448195585889976979578301977351432579564,6277775275366986593659881453426168977943793976236188248557,766329988509150186246713440612635586468124269768747502,673073237336756725070169483650222971044561376445450018664691313135,766334740262962784090272466160860430346748297662048752,766329989044400740112514799769686088297183879657564657,6277679482703178722450358512676326733000455458850099046898,6277787247623024199083861648530731696194938252863666006515,51427780285024446294644692283419537725015409143336684332919284,766340949771430166689209693372841688839800877537962485,3451190793341484836881766656815448196559564492291578000338568051304950,6277805197420535480448791990435221112130965843772431542775,51427633093616794691225749646557434218005393551305594123987448,51427927425548456892750918920102239254460562666330202666576377,51428246187627267203700507101322963061024196768734445313599994,51428246199602811619989925613083956580301419831795156570745339,421287938640317973252525653194320694252564764588334076943834425852,51427412378339218842510497981547439664064223208103847052847613,421297580709975170595934654047737418525807916642543656016035588606,766335834515715845406002733164292048145004701888686591]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6358529779016560242594518156165567677015729246058838372989532560130865325088054440484130060271809495228227357705389223088402731584360622388570825153156565548731403340598885171616395060559424256044175579437097498942675026784701822195479941472405864036281222488101039073405370781803928489751700077774200659963341687298944913653002834798044981645520226281999100350649975507069524385007592182880713785377984002646758324491457232428175889347715697189518158280748461260531947270084211760348093144442634155052326792618037102768925011050001117957768867749966827039109784750444782963782037592728097429868101614587540009488724794940509652565107437443890076345063683062631072044250221820858570289204311919672928494620826059907970100859909299666797066319917670258166183500108390965184328712462634362567551652381596255467063526296148917473005525886366210794886395541831182605406218866394849673290861736835914462211735020133727747622821711051661983861768009345619454691422337895792434443702254572570264729397203015150842298084322058086526461915134639587787172831403538473840709707437064824846623229636897894056844605668912471199448828118760927796928708825884656944303391946409773923887915957705757060558377376323219843890828561082888763343790560247585354599115865172867971546631751671312072024626128763683987828237302531990034293178319767607602185349391849930498331192008760840154017583706897820017469252441605150288346085511625905420850537311796884274636517731383890687356608020854402967326499572582755683661431936552090921571684183647367031432949481882847682964855233298469966415722266048483750273022590244775986081765963392053117520090004048667679742608432502190079262708222936542649789221904133039746198799117960897264897605336240774785461523007296093470405958365264613993007867633955765108511181054284962355497462221756529456374974393285528252036989191533319885166269681782677671106350785546125090037112764812264486793416879605393779267390045338342364089154808225347047872765338000089481758358511705968172963861167891316595420243582934507539658552563134962209038283840445468177311486704464478057883452999616247957878547336284459945930168933557971323178984346386537828014863888633702246580384612154455076269908031945471587080506095586289372367019034654283350601868222910752138287329701707932995623627475920192014107474202178406165110293250896624641863726437977220234890285951690523883336558921337129560565294483048339678395756947716914740646193472671031560059933049335078974316775095306722846697082259898645596154887079454446924128322496498363982410919895098953276050102381881571987209966922978235278716042713720423489978889988266098778523040438034486478144593746784125502250204405276429091263944436701488930085127858797148239606287032780804901302226770555514180740692008377785015033433791290498592891655565718802748491011739708545583243075006205827665273421279129383900061507958932426454751322280691252453453328228892060221819847342946356033778676654630567452695221750845861047592465620217849315020012881367557060032449124190689705255357286015345097135137409309539353860430182662898191634214159668170738709307196704890429798202678331960324375212370742806461057727067221673020)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51427927425548456892750918920102189736858991467291988815391234,51427535013902179274338814712347676781504573757289019326474755,766334007638652844900348196156905868477450387375663620,6277823168044891108683059529076291045631752229962957335045,51427927431550480392147419601158042764074261349887411618195974,421299389398118119908116472372631578941441374642569544139797834249,421287938640317973252168781349542015696261768103268051087595285002,6277679482703178722445041600643669467789959153414393178635,6277811196886094801187613510628590207577289754541234203148,421287938640317973252168781349541528918428862021134750345452464653,6277679482703178722443711885840330203378582221534283573774,766334007638652844900348126827427965217696476325882383,6277823156352655002585180267589314315974320559872753936912,6277823156352744211012486265089671626203117055061393811985,51428147976199565219981175440391038412179935518479788956592658,51427804697197314911630562642543480504357818165854651540711955,766335835942979871665574819268824259575656563145583124,51427804804962966399988339968657781766524939340647406310402581,51427804804953100148866426016972051371425554080455178235292183,6277823172430288083154139965390694127617067885283637602840,51427927404596369419975094684734213492640815172603856016517657,766333277378483244247019511777489148994526507137640986,766334007638652844900348146639304297062239391410694684,309521760167550375250668061,51427927392623748006960339308199931922374796842218958783654432,3451291181372653761092517520810357577225316056132198461277164923136546,51428246208577892951831548448466434868321902022754700950383143,421287938640317973252168781349541691504555713447375228569083062824,3451190793341484836881766656815448195585870148178284982816436178725417,3451190793341484836881766656815445535669337106911061517008088412072490,194973901179849511841914349964413023566107537374404969382032179134808288576604385548413483,9612578350607083334994944608910731683362218723289333115436,9735177993876354443663612371082756418051717853064021289517,9833257708491771330598546580820376205803317156883771828783,10004897209068750882734681447861210834958983815317171874352,9710658065222500221929878818648351471704185903857920256561,9637098279260937556728678161345136630890486425993107352114,1263109528548140241209711899135992843828154195825236782239066755129132706394081598312769169971,3451190793341484836881766656897128593828230714142028231450285902801460,28272154979053443783735432452632129847479449566318760321570083004817844789,421287938640317973252168781349542016062728288834512639038574438966,10004897209068750882734681447861228970765135726391701416504,421287938640317973252168781349542016181587462437900730021241563705,28272154979053443783735432452632129816904609267231492208278285004445100602,28272154979053443783735432453301255656586639916793271566439827979570293308,231605493588405811476360662651962407650662619451271843445157487990370115660350,46051902816579983074601572879769129264291821525414323834418042310096464448,46051902816579983074601572879769129266950277516984155580225656430657153602,3451190793341484836881766656815445536805132226794151396262109014960707,3451190793341484836881766656897119953034743824001571532800917866162757,205412468221807174680299281121621672956251605518629383707671160739511176430700091774118470,46051902816579983074601572879769216391864767752352623141785076428438284872,528176724523742892225999826558589919177292,2416724952245188803125143972429,85080896402656396549126194006313970254,718427810754789530071937452758212270873106506216417873,208713946784002256839533280177427556960,170161873994436414613859260551993436775,766325238628828859482838904709964316247303953721993832,2535573237251014023956775545450,37783417921032668588656,15542781570877197579176726924860421542561377296196463156933299312728293409475445435003,4543804501660824444815410620574334,2179012655275465051884344224389,309522350427393520863947405,766340584396020833962506378763532399517178361785232015,2535592586705766480248910162576,4129890081419255752868895173265,309522645665364093011077778,2535609513290716693142194072212,421300193063317633912453440583506657265376002197620041838385867425,8999580134260727791651605798050608010505090951164728847010,2535609513290716679941075217067,6277847119133723687520083051132667542232960997160465607340,421300393930573169210177821959342779218185039559771074723698846384,270824178864266266725853874,270826244899602522196093619,28272923426399542763390260245720931376064149911514180621900405893034814134,51427927332760640941886554449186696597388661699467666395638455,309522350517454507020757688,3783299521305050683868794792633,6277802213399790467529744054194080767744869143717629799098,3070215825937757376390993586876,3451282952444899894835276277135521725426969643156223606984684562950867,64474454409112588224182001187087493844,51427927332760640941886554449186696594969186440515146944490197,766331816322898932927898571385139091182631440463833815,766331816322898932927898571385139090930429861331086040,766331816322898932927898571385139976806490963617131225,6277856094581590648012011397192901943402626723339388201691,766318296228415371392298121900854119673152393710611170,36750202129710532733667,6277847117308541726168604623561076245061428508991981759204,309522645737445873887750885,37783489987423336540902,766318296228415371392216992270908636214095345190578919,287759176754973586400717544,276876482852898336198142697,280504588657459513487665898,461828406966557793710746347,3763488853160849721467804199660,766340221295320181918330810796260794288844036204014317,3070233959382329738054484142830,2337507670063300966395765467887,3763492480381408760679576808176,10304464406750457861770589613894386,51428270719527079854229736280893845170437738053771537918864116,25070326067008033377683222926338805,51426750322304440094275225310749353203020586848923981081619191,6277862084545114546634569117619021159553816767114679560952,421296576079449385414702018449097876095048553349004157343342406393,231605493588405811476360662657809529427827547541691167446938708519812860783356,18760793802758172561453920119374350964465047337397750534100347514360677692740681575169,3070244840157428127490381032197,1361294976529536858080047013021757680986895,23204037341696174039784774274165523,691536856231860154286297341609638661761813,51428123456269815016513094531936002783539602232355457418537857,3783298312084155221644640496514,4326845520656268923980413987242305988397312906,766338759659878379824228888069254101716055836230822796,309521759915375184396987278,6277847101595436403382946109855469088901853139515833985936,421300393856989426677947148685527934180310551179101101071359421333,51428246235523233799109958255412961350665847194086630734834585,3070159005391055660314035792795,766318296228415363416199871493610357201635719106669494,51426750334278888473588627100037383024449563514466461130566633,51426750322304440094258887768803985015198932688495968525888510,126291426936989628764777017964067499007]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1448114014772953335672790520779373751004794990623144187425448015407794881840615895656173229690332878556289126014934691616637434143432467457696423206218691795535257930755350778039532481140191809898415840194900902238207626735517909381868104391110803079019482401161144044721348992101652236761555547081299496827020919329383021117148570915204888674891988601115990756172923448118223717812877236478619924029180498099773613806758447980429581981395832526347487318683794228791668817749549090315972793579295414221245343808148515400407447263211647011407541242088445673881863363694884871498561455592996474596163137852149743462197259616323971879089065262746771981270073888646436867687600996991849198525276976943437581033424517264741675700480707600812953014285364729931981795064427619882432751730370583884761818940633195623573452665809139223617546225420812536145786562058340363684855181283747031520489145697778957595770444353594726072303338846525285424603752601277347062171930165987371790091192819202824745681467863639287092110379293634718726700882552090578362892885730497042526660072269268542206030530491538189881914373531959274451828052142991176043831820814561007273533708794077913054170965368899330564792108946174601692382931911448738988461809837618191333327323116056974403268117465935468802397745275029062293046094549042646078176626450168463968830177479156525302987058557091038640959899424344833393381217927484287193973383364914981398832515980793695071094765638014888504942246312800863851965074329196841876713243978815550243908975722782272781235726210204340922311933922666117279963661108971762896017709597670782441821829641442417151418090316917707769356416488717632170520585260438324528252397850320305883619189070767787079849417102979965840106744351861612273869726827519071698845746674152031161028672686067279462760045033278539325421713699351063758123053340219912140115197021532008714773070984326413281302871161910630368249876514536043833043751936648034552244292243478232834043264438719661409181523063735190294386121492615048679774572352019493182427699058386711320640549832061530246684847047520377677369269828365380364785696532595415299222042445430675289282147221509111530064351998849928638804997423748611886780781415676583208667798411645444098745179937514252828713382251942708473086875228045033549424412286903559542467973534137566683266551228866449129415532827427142742931252965393656105014978172661660600785025493204308647149583876974316249615405808100739706978857768753620445805052528158911297037078515677032811704325022093930294634731570257241475765173980912486591912841939836073357350909311619443317483245337869048017445354883431002937716036009110818293878660071253925830314486766635299523790707547148307879638081839923195880185648476075864811732255407393966223789243642764593227275603050785603252775283525690135249580272628850993390375057335202154656296220201592443801704091722186981471187408904036195000664213131234037768000355988974925408627441613563424597828942438198211685740199209108894283899350480719333635722527278432772161342455685668446875631701238169863436958544747480608514151926920567443715157311147003608580109979318125587987046220336958939346430108843006163001469661610387229879158236283923042972958533783501179380168081758191618351129246089328715068605733685903749478411211637577717423016625601046157874454303305970377963821213765418285020857537630880617500670472290832446367188747558263979601368097397626)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766318296228415371392054673564493432867482500735577096,309522350427382514473348106,1897312203476220407614346548444859965439598069770493200813052285537754713999060000,2416720116099134441443790302241,3451190793341484836881766656815445536805439274613652811226279233858595,3783299521305122719464814521381,6277739348002719270572592788580122583230354006269467438118,2515798845737099586736362105895,1524632500164478726214872552871754740673577,15416433952269241792575319038176299,309521759915348798266420268,309521760077478384851758125,766331816322898932927898571399647824511629462095670320,766338759927525437819781166243960632850764687169956916,28272909946427414563311907612800254145827542523255421546952677340342529088,309521760077504773130824769,1677075682668208464557948565369922405444679,766333278002964003490544700278427942950711643241589833,51427657673417325155595807522433734743678309503836106377276490,304682366927719370751421516,1862087911828140880508190338125,51427927422555301539497229743621043199456043843036638967376974,51428221688655085639377023756341555359976429038599232076262482,51428221703620861870427584874012332650133928616315305172806740,766318296228415371392054673564493433029612087320915029,766335836478333873365005526321058286718698494430162007,51428123599955158022484120170316514310032621932456386544151651,51427927407601217946085968112631516832791546529790481453689956,6277847119135507894145259332783031706353548292984315194474,6277859090295240887387545577120425861337555983468892400747,6277802214497031874352623735137285011595596194703461461100,309522645683363088961088621,421299188261113439328105683796943237173314323053134345573112360048,421299188604440334621693947875279433619307844451510499538602699890,309522645683385090199989364,231611788749523075270774429496107910587923007241403332279517278444183088409726,2535592584787124941598879165567,2535592584787124941598073859200,51427755765104927940747989109666406544246375641545426651720833,6277859092852690210638767600626879849227192689169880460418,2525695108216388159634749992067,766340221295581522764215766711611013240369414013332612,51428123608937181843806093625708472641613309305510289321897094,51428123567030448913691531761588405998658429332882831447567495,6277847115115664762194405457047353857985051522454017944714,6277760300090236675111144773138111565261428127718186560651,276875449727126210991500428,84416120145490741490026515558602419341,2466271571725911845522662108303,421299188677964198333977438928888908727260909113007989350303411346,51428123576011376475084485676079314280284574494949628632771731,421299188653489171395685334090821079055908589039464914726262549652,170161873994446093547750743328280325274,51428221679674157453557759765122464099934758248659404432223387,6277859094680280979153393971541769308826992570754793876637,26861594252739836357790,301055737150991461452950716,51427927434541808556203906054230451251875825785210464575565005,51428123599950041473168675719365525840210693540127919903747358,3909590726132739365,421299188653489174683439537330097209481066892985536646838738103590,51428123599955157621059817561023827731558865037348062853737770,3451258265255857484896045378524927981308151226700495966164821939105077,421300192867134260169544455865677847779114045149903891429565279547,168829156612010657986584906906528263490,25317301314020008175826852319842476520273137857271829690898204072591327618628259556686,206050947998215570072203837946966322511,206050947998215570072203844544036318547,1687969366001441487210405885770121432313174,28272802093475303357840557263959029726551351673748826524938660585495997785,6277823165487263243353979422318899555580311556422349761888,3451282952444777232326609934829895906399064770839827884277016569458077,421299188530853607704012021714940511023373888690523810963293351327,3451282952444752715397688458866006714382506679011364591941432131333584,421300192867131271399365169195596496616523118052672951103293631953,421297581372123998305844871960284041188367574526480953563583753683,67130557591647166846538534064950390231,1897312203476220407614346548444875676582199376977107309054437001852961343048035800,138255939232536870584416698647663914458,51428147976199565219981175440391018605138126306731477630856667,51428123599957715159624160537245305976489883771040995340594672,28272909951365736334853378547040559421912589323927026105839567850750488050,168826073685750902934283908933259865591,766328161632103521288675312079633291182742141285051896,2179007819424612640777969380858,28272909918450221159477778410275881486038768513919469493986495384041958910,148885219146686624888102882188465057279]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 124315202176092537913307881232832635649086696919533032634397291284967419468366111899547012385452813689628702637473141109695423070059814612069898607450343596524109097506318873450022543463405211135543576359579505192365417171335640763224936485370944897932790421233846094857240213276096948737772520908657027111214828438900705328294376706293115661034883694413342061421437664077883543987798499635458716512449120422052499367585725304472573088125577961010886464059721117657910780065898979942494684167796189796864425905191288053892844791138766624717671687865735782302942200286948677240986079955568854212745600209411184670512167096420119024596343752221603895860841343347100683885421767097819763010263075203137612575979811410165365538166760124755470785564635804611137401260231255129455390266835439667848518833748941793177466254814740448985356696816015745679777396669968408772324793013087495576500535849238850063971220830379585017388576536582835829326735296384029200120033324789049954153214511070145216049066566115804600209194855346224236623880505970455009631758105742935299650123092521479426704734105271936930613486038475663273971512434252901338961331142211455282232886896192150596363636271576998345526716246673184032132685172798466254069291988031304184111457206479472835999044577916165828253379849954796431486737284698069440860909526759628101763884523285436315385574675033054931368966303147606379572069873012757137925200848146103375845954672886585091127450726727482283727880091783478620457938182088058756894994243743386662025051736714379964457893913413972432167959457533359737850888064551337138300619363965068136691396917294497101828962952559026429023644978057779324068415925709952984382116385434753897203246471491410166821014663923604056603756829937656466764364210769470765113960199370105115872739552345380902633542145369556408046301747069636402101556282941269783467695892896269978305287728805038989013422347093591096263588853774330207249667045237670795307866557808362611609026946826711661514647797284534389498597362008232528935688775575436400924944069233956690064002300521551756927557437136253970209455957881948395961489561861425986400801419304355805567284891457227882083910452325915830100350938860690905058310071884676383119090180991080069460453700006644800657134151660158913274653382861798351510409616940333912884135499306824474143464707098509250763746317657003751976704069176657658853370878873868160176431776594410767811901281616048693130932456482221975487957376182723438482677473178019394710962835196186921738012362294379103830668943190714107342614956060673568714738707845224064483981463292608586548992073189950292094907335560139324243763783865897513443201237769544127782096505924103663642409421803304423383807731525267771050629110917931347560305518622256791564743919676408774087932094771470420964899322034474597956791523015279074166567752527025642549135955766525437683412610541893819715984901709750935217931669610480299713268098315559474582592302958324081829629497027033286853991158575646288337238664404507949736339458791012199527070546999425036661427877890121633970794693034227802097)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28272802093475504298667848951692978547156241541687903841290566454149000997,598938176392525530958235143352741496926001,766338758321833667912391499577111004924808581644431297,51428123593971770096243951637884397189534976523501383653404610,28272977364390614440609485339433759844390093181543947752471209603535089617,766340219823470998815309703261943721207828237576974314,6277865067470759198503673340176621421682116421626396815346,24989077542822864908524257444409331,766340950574289664266768805104360079043033917254152181,307104351286267039396147190,766340585734196221615537095211348019473424449143189495,2535592584787124941607737536504,9817528113891979337012235748290553,170160737931887632672720781382619967485,6277787238488371329599416486954431590892217159116452671486,3451261558474144124268656737739039087448379239481820699569208394395647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 924180764858907245330328457946481838477604237578798888859267540380840530488445640996700356196796709535447957463226617369453315682212699121714027911666845525869671212042436405115795014110629801234404282120933443813402522559083852428612021080675632538842953137159306682325741191662431834511342413281901620212714489972837157895092438216118519363390464454665011301032891951326530293930375519122760630753853980556889751992997937113802820023945499580191292057307282823140192513684094454741595638437976368333884679397457861341881604210892914664976653011360255681463261720147940542289004348629208288292077287637951054927290166412672999555876173022659571107060377402590988176069644098892894391646543980029084113840591356047547854312918628575562923676122241275174414107742386558008548325315744082442049326735546237281669041641267414291397772481464884268573233965587477952213021613016318205219622273125172343781411923928475267027249619490981245807844717555086533166767443437589677452148823030277144210957917913588436192695119275033943607492836216156016718521260730295858390945002974808459044790044163518827741189294355450983970521569182046382863303208869624038422820256602507726894731092927907318823677225028653398553292050465120795731542465587582479361638254291920046762039984588272103016465395500245516670818559124282113073970915715183353822637031758789175724638603156902110267184221274787803718112051215902608366514795193795596493172107187827453825279036958074052220851749815578882010816888690034863858546452790767376871130698238464262273046405358537041826132133856218390845754832783439081030221532868206820553120183820122556635794601487629283795765511584760718925343414244432772426946590922966467665585134692404650071851862859915892803582731813795388354082602869289930542807992537141020877434237919048020585381390230558919121334049727179301372411548198071985154882401176328927991230148558715358415593115328421470170116000506467640822328417327335036994477924030088463205163854786701390665336720265478072501854328852394808293000736235546518917927102686520814094480342561984174284589109523710116560741013232424254554045943956947168101926375391346661816005625560789527366915581033718795589473069945019146692983367723398919397720535453095557930681905364187008282044589759636344746596953975359389593151886007836070874893855553770776763121677296051387063846671266908435082411708929756145429447938483845226282096244617423315826858293451710199756710735570895298890893485971577886491860691878745272639864230631268660591247487483521714741417992781924934350836993552646320614208431151009094879730585761509915203232529905485520352566938288130601088561198072696562017035132497549665746707914264813994577763066312135199151530066205783156098232716063598008959194175604893457231760054110796037433105973967578611857827370632630554008354254845606110675695692501185452280775645)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766333642263243512174618674946258632417951657556848774,2535592584787124932811644514441,6277823172431001843117427803361977025966064919270716223629,3451269787403957907001060453726077090969951266576809436721513317675163,642526221317092234733374724950148107415797,421300393955090110189800546389153142782099753054005482084870435074,51427927431546460950434326838704258649284235754506296719978785,93545516754567813324842450413666610723418434580772,5263574805029619586935805599109574319678206250,6277865078067850309393440150802979387661891325653230694708,206044457329920735082667708495446946109,2931641501136716885981953995070,275668145617488682209816922,309522645683349901532934491,64475022564176752030557602448761729374,3451292826878388110711865542771767126201243658811227890551630457090420,51428270743478168686814021145681213899311661469545869335736702,6277865080990987562754997124125059930518153146170569273737,1524576671777359332076091885393414470644122,92084773511370329790439512787849508299666406158757,83315049791283420801269739815881007802469359333802,64475022564169498328029920092878582187,573439185504265489785087002839700553604145389677132517657358219806049707258943751081882936344340348056004,573443013893994250224475205417058548849268422959975977887028382675882071349629058197237634750473355801060,6179704542045353915541753763906053509671586609303814549995,1897343866038256288713514620044537435929153047795213727718234971701928101092798961,34461093385458876261890106790864806824802567944227256107946147503512963433451317531208583642340306380768362487568747806732799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26201032231831967737567765317929234052825407587509507308322232304336557560715694890507488508501982947368793383491768709100294841105507940508179511093215633604601596090190893393920435014986522981918996029047919348388548458271298738372635143914250684877108785570285078304279139749750831943832801733490654463282679334083051006626378297325145702036276046754518480173025653989257576648505329160656443883784892166425502887413074956681598798869017895465670852002431706411439004630755648567189810034180545813759644060927601371707603804717911363398283569547538692783672077598226102972565899344529041597943833929646253097338594694956435544122434444969162851640131960494763318850651651170299980892302123709381564806897710092954504120615791335052890012407273492542122670673257563532257868013058073898332894466705939679989459578425455060059257229878113138747656528791132318842208225505238449939351986754351594646603555834119526809729959149674814071117050152105320682128688904554216418087799607732360700124760243743832803602156364851955845563740220238414129712680478075423302073171530263006948563260411367575358945323282770538013268689319848368434376983757402917468695533053951329887173999470084414753948620865943340725629826451987446657065160352494049780547982750130430180056443000019025407331119208735505691836064005784006191671854697079446491969336996494053993517439821455985101845207395852605637529547215037217977240094408302608979598369682723082556626335590704780218488102752269313827128437067863782870087116761308211933626176883848578598287419178575264846557369533208553061038700686033077215605393868649381369086729737510584266258590025548825142776605386712529317928379689481866412833485580716983841441895530865197441993037024015678589276241730173668570431179466822055686697073692627528367203921793691309640590146685580050200420752558877636085652139558947891675337377344769818711608219604550658506682128527137807593191849426230254596360199033000173593534676433270114253839828879635039793325079847854513787613027265314846140239782791502648354507321923520936283753965512256227567794974783117707890892434015629028793271803895527060152732379341083025163124451476822961749679658219263578435790711156500866884688542991104175188816276160432224609939298354590953732849729378825237393254298114545762069007663704543243146228214230840786102244612346275935038033651863467482276341760458985076596557716834548598667097437681209743573709095660697708936894318675191167270930733104062651817595420213059155691926644397765200906034352963469780117456040414154045156315281190889899920942037548910521397239100215973195755404570389691477749256131717575367354981005309879112755891813628435272251091255607783998185352966336964330132091162647743121328310658312323507339629628002481716956773393281193713831940244004202077425086011755017691632189040826836942055137791414065908124249090083305397197104334665764041199925464199252377118802)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10170294163975026953279997536118287085261861479,3451292825472145736372430674259484194442372329374601639605157739508331,421300393734326927146257701653788124711432668827866110175424688748,10170294163975026953289677797616764857070826093,3451292827079230882240392112450538192139857704861646255861290728043132,51428270716532828374764386469088284412770900566234515622998659,87698216571441294555004021119568972601137163416200,51428270671635863451352044005736398727156366429062042110800555,206050461874053708365145157361873892016,302259497341767511475598001,51428123614926049642960916294042666768019219505744710756348596,28272990831204130677071041490994228494448088298946187184826258182142046904,766333278315266993073775919521990036661010145278833338,7870416797987228882221728076182203,15543204031988805528369029375963458725787148471236488094995520374066936293396812542656,6277865080990942983042671545818824012004361813450147902172,28272977359460529673277510664305213410046027593025373086040242607759340263,6277847118769953964512081983156286118720521357949337481968,6277859094680236475664318583525763714842334214381026816766,6277847118769953964512082145435384497295671745556308701968,696981372074324490308398213916762764522313,28272923424747408900063517418396446927730493655027093385621892002866836339,231605493588405811476360662651960444999950936251280908302374528553436563682164,51428123596963462877282975606016295885768027079756957959467935,15543241089980489955334858442873873930782025198241788999660811747730840788341409068030,9440938850030103782858809741869897047565039576400946934783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22880329832516657790479984035536224503658848731857881458410149347064721645779308283064702597314127860017028410205960511685906277591117855233944826769262834805653527680500661327918193285986733231880436723223402880707540094957392578380144372701299065568671425514063347353933766090604417648941700975107390678290221703116927664759394053662925774198475629078945470491795229270727971461283544048262232219664589717563986162375656795193995700615176040027757333709024947950269782939003700284063938525389836909518943173725805871144267983791747329639829083893076695387706014478295528878706035839714276750838574546598689744165546753537901457552278133294239062294520560142328401027073653044815527339022262667768559659789081495493380274394161404390820213840018048497335497084468064461096561957293200547075668938793886152188412233828041404143457139120680860618666230301838175468819162509335530825483267415630369734543190720225130193868152111607486777883383879438683607224285551942632793367091575984176147299791200181899444816673940715296669742470846052691622740042852287871687145177444168131954786244327786876067618813550962767220554015171917855398266253207020749737893853908493983685678081811484973727090891847983935769797354798724279882283620924440414959593281697822090331629978119352898240105419964091890816274394308433742161670545717986353711866150161486848569733909150298405076733469921854479405411622031173038534606722756858461822340753580269196828624563242402671967631180444693956056383071565462900172100417766860032482689331774078544432819716089884048784019783400498688393692665284021192879300972233671400834881022483104847800767224904609932368986374325668431458904419871003844230919886206710270917206674004780761081712887537444556339803355464162846994585795517459433361160714020430677162757523025212471100679522268070398045295174314771345967223242161796663547774659967953550642701227993695902746890857539587199538851395733681023827789327465742932312194556795474501764085088706384532644383999814386738233611332937779921155337214464043698366426741608779730292891721632739626335216421981193363247693689552088714409602737374384219381298963261350953380163209360598417839378449551510535549702815640511817975126971853880366569785063569856142469613292487770927269533958326710318359077761416969240801889773611172444741543653783129892054983824284215164914014162238604286541466877403628510409011921035094585415504291709454609072116119649698920347404709336706796418794157103207475269861578475351733515048475003458201926228916147387625457461599253404999442720550439050170417055913419547752399689496832638258622115862981952805950613486223413616078349564078331254971048542926636536162078009167747309904811420939824773642315378272483131339353839716300373734453201715744502124986304264132687150331498151274568902689126138403121540180160416137)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421287938713892725721783849586715589054257852515016645117375558799,93547211867099229666402300022727376029301639361965,6277847115116021595895653429957680091133388771871279166894,93546810197789328100984659485326117962664841196975,421296577035843346936215538569033865311378397957761835485711709618,1897351103043833620975728617751028766108626931088192809342909492874423899347989944,1350399957800999517629576061136904492398011,6277712409604673824512956300388689339451384992642142451133,3451250034920561493503693346821184405461909734492013391880638539642308,510162661878943100924941535446368376722845206605606565684926887377,28272990844369573059220038167472411088941115932644649580089845322593220087,51427902776911930328517490929558395396696541035619593116595711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 22072360733063967438782408368468999081102490683560718244205646258618368027308022809978168179468994907943715506945433941166045785623245645411272735814898706295965774484747408865959501077712619176030561939019743683560794749799103463306175403404409804806346572737366571971897729123892676725770379252081714115667337839442410616568170661770347146222047223890500710861662367487997074983339143184563430241114275804505641408576134329449310745447079441687578976196667876942506218060001312871235330481100803060123744234163818486659881723725057847813936853067534793079706008948420857065745612591819379200771663186156263560161074473657674238814393047857467329224374798991004532611497678133075782319193755658678947275829565698103884643235397738738773909255301587545527941820525669977942783351578750908526510460401015851621727564956029402873662459170034567238574940266632596717823154029730627627192575072591091290002854652838196114149493122323579613040062575591702440054254792520038904413741279714504476734778474432195358046675239691209896262292964400505228628222079989873162542351559159524287279531842963073991601138753112495696551082915141819654713284049993464220855961446301203912315144274704960333282014928112386571670903154174940483940286353734621950926408695905199383119314802196216708511887915122070194479269117803423861471299927282349203864611369937786827017723134484277775320961230610481312211295608251724676485262802086647891109567758166089640273986383574596352661608382511791708741620144865101684243413533989477890742835001903252240142236487102553516313530736692288843979279954471845070243955544297131429619631509321665969762643836519136944155702360973002093610432344561325661091432620143741255800489056077637068790968050492314465089724968709851397800331079367606762050482542093098904426249817890115437632413612418982621046074719499199979844278698777912080529337752989896052182521239905526137409729130775198676178567349776347385763587454000794083428565969947945244069672576621972167384645153619277765390173223129746686585485246686443214830289225523888172127005238430480609741806958189595284582959211842719679225317797955700165653383209447159542112120054642712066436669949141009575168679917867387044848221339455786145061638147984333339817431310989930310506606845941806956584116258769533482036943016614492183685915452307186882105451301105699007448994704821957957319564768776240739585654973492565022271665697299078939595020179356836051096275489503213663449249969077909324519658636380896852050343482851741846797317679947413079691145202316147157632803434404944837290370659424288110386879337952628954317768247482672263825301446884036017762069543824641097901774534094559862213914204179188305773851170333117520936265714514768940709620853215729643149787251235625833909157721428232495656384595445)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766335469140290175803266330503793477802422722228532839,2535609505025620475031505647208,2290135962250753486505605483322064326716924723803274045602551635919473988196087402,51427412438204152784630945140061593165197625555126429551048313,6277787238488505166742368329052124413141991376388342822556,6277787238488505166742368329052126831731500368595074299556,6277862084545114546633239727304529828477224073638264059879,6277865080625567551931874333327855650902537094533574178797,315252127369072710683258855193660116436575958964132699435320226795077390756521842762337008992549405268291261628921855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7058141043439567511253970911810146844895982602462260694346864741242295363216943468013117689263444473374787919813588849574850411185025446883267738300482095257112033358975431153335624633640114319934030603929636088084469671863139434675999636526325932055585693545366979886822499675900047675895575431282991651387100128853597880258940427882207031430701979162039440789539703312709006957182209342522724845676866708675069814899404222206544224101033280258717494452683074173254527970176984813910615957554649351299037038549564925789469672691813438742616198404741425557061989928206996717673253325589323370918014377284595467051133626788198831914467461527834598601595716286653341231473267888980211408238545239459173077602192664139107863720391131890163103920269107598902906407438461997910266761430012569052595385941025514650363035171464928107232066040630594140994347119952135982149748871467444765428300141863433081066995948545680350867386575958140592879116506168752655763896358191057167268222559622553797133959415714850488949031130205879491163373517821335307390418598127710076164344709781468074700472250977710303265079100943521930318432343509982082173973134239659340588770313072774310468681454390203363110470833151315732309620074758078943787286256875882025192584596532503124487756527563220540993214427446007558337675781103161575090441134960023240142528224366970506591886180665167601609604314198198221134449579927703534493877731234178617612034682432695332069407321394102238817882970610830981971130435016856110013148609673732395964875082998211605410170711684707785506237051662416491236675185211885291302215521420039367768697375261389355710000574739021430270109539862242212907206312801119493161820577062337741775239295104694008574505687220462992987376246809431823853925802815245370220353159820431212009692094908949879626958896801999322964309369114264800912502396628620239098810620337500201834468319516793472712824251062459788441089789445204653759271199443883959827538208944862015853433123087166231921032290455640290949067320273936026442484492846229527825300843066047537886907152591458147459747707891880223978494638659561429343847131589509955817454756463736437472053564519253337451766799583934323828781806724603049740461962554049214736600228915597889871275694172464505028331568572607902265014282106435451556455876481339365350650770839272705690715277711898206298305418337022044525378382575089535899665693175872350151285458665450846272291850982987003518812606959735444998109324592976704068480496714337268372748735935163696226988624413253215404799688101674852781426326347051386083304743868682615592928602649117377408748102152210052359414821603661019696598598249104883923033359014413370134081256116931066118498253691815899646780856518768891565842759133828413744102179445901079628350057200919433134871414909)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2693845784153945568554172954647,11419288354222330090452228941079848383040337945,461844935555492612130191386,766318296228415371392054673564494466191395403131664412,3451282953047575233195001162926738536078444524344577388226270551488543,766340584396020833962506378763531956885418973582473249,112547758311488095099540072910522079570233951172645,3451291178159660479810236481402811456939901525315566613067814409746470,421300193087693880512973960079071327195286971977333329118887295016,6277850094750834285786439207633290620449434498106343700521,233350282343354756218894379,20608839764036406969053865628284974,6277679482703178722449029852617727325389010594223845947449,257532193476997654453532730,6277823172796644904948678866270719986076357205789102192713,51428246175650260170703827329655831092970433982201334649469175,2535592584787016844212437563640,93546141175433372344569511792353827610711800822009,20771703161649421074463300178688250,766340584396020833963480043400708132366847348229224699,51428246220550513472783826782709436523680080677753968822892796,3451291179967367705875123377109652244599372584641457173314226481412351,51428123599958080802751329990846690264340871772012083349436672,3451291182176588676832212565848847637254650046575188934627832666405121,51427804697197680510058237719035506485948594872696583170177283,51428123599955156728904781720682341347205598368982557085022468,127329380965455509821545949168420696654910784181416795757693120234955597518903255803115788,3451292827280318877004355544107285160209982507539560181784848887068947,421300393930582154888734753171696109405913838045954194418657802524,2535592584786602451478363683101,51428123599956619657817027918914101167402387159817612630047008,51428123599956619657817027918914101167401353331371807180241185,6277823168044891114130900632178901123667722599682842966314,51427804822912032268388561075858930595844273276000969285843246,3451282952444581019018755865442957232671197236252417006144946288605616,4697654128798402714694718883248092550986551832126053795455571860374576869665543859574837488880942201872595384,51428123599955156728899333879579238737124610234901750124788212,421299791328806572453263239087515137933016243191554321988011309557,51428221703620862405645469638747288046991167159875981316340214,51427927425562708451611652727645023711328373357091066838661623,8544974933664134852140731697296811642507226087392908073826897747607818931660683792667717269240319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 111645528776802718050717317293213018745875606106982757939949958484065113468506330320276678786516130900554904912833919147699286990248663403534478453215123022618138716711998435039251694601536134587617795876498355652855351425510963076358759172697265963194540631390912846274945895810245489734611781623814784979270892109253995814813730857420843934078917416557672284196095725160367575436137637038646398706863056912652054831402299688817861654186236330800532504935951459026157851313767262543257567638389749078297224256671168303302173794639831887352535872063711573682348877587674619538329688238612449716427504150291419215886662290049778794427606425575103117972387347439913642318309646622817810443449282987157776303147824305718374440903186146042382952956833789548242488864392483311947581828185294633894826479021498214911262655530984908863023453764376304929336289873694592603145888116068475586950339982808988195214072631897093981221182318806926416768701355842092113742386660698130113920577911818082464233205646589883151860213252535217093132510156896876824453560555074215880839504170723250953647841623648350032339935276561184954146565857772802607697104768699830143179015153444727921229275405605414738757846002699944790739304682657251587972751954364520681496273565751086541713661410002142866431131624468008320098785424728869237591548055932998985415107812523462848574855691406811811798031195884116799169440476383275131140175952933107534778967769165354375845635407017186390579855760673075460716838580266738285617350235992242242720070261715308907230356131095460521930095778133745389651851477869879717610311909852110550480169593789212426586367965632807555294600455775103827291000577133716208379038973975675242703929756509518780963945872368396516174092751732178885864535461310163727387090802918351023880376023879410382757644006769824666987944725924838431474480854977193506559682217518280602864224547668688992096476131285014648503685350848521851424362965696369796791219605282761054515033032779812283136782035170384101996260128474356546054394516311421372280849843317970911932232425987706090239789603668440663058869815253941013717490006735963029770468969611188825011805291474146041735318849796326024923829329009346658348239688753511661184389016585848644578350065753191031997908355440880398295478555025422883714478840222965490599397016995592895861438474214519309779651126876064586605382133907042792031184810538868067615201672974343437269779872754512988893700596103150752090338456114354787075949256161926742640001618504069055724112072320100697964881481021337500429037730195068187965926140583860501111202426171253270368714664311243219068614538041571662602816154776745996083674746666967081542043315035221568131695431941814409249698421950969316884319796185563293955627962107271952640665247661590172786543723155848957382627961520911114152360235415063745873604582189277810610830135863734436390894430259790141106394745084572545556659811672331249589589877036359475847876818503805)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10304464436973603352116523476761133,6277847119135150967883219467722075041152672223482197981800,51428123599955156728899333879579238737124462660931565846182528,421299188530832643923143343141513123734509087024073354929062460182,28272909946426007707798653067389136974915397380592201166115228093975772116,6277847119135151076777564972077751719447192200291928128479,421287938640317973252168781349539581807106910575168171098970930144,116211479588524953606680224506863593508858315920293714102377217533048908900321576527755335170570075135]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 253916167183802791355579714384856701363679072871992765684125178919467969464275125041863627944891006624599513668946098709835528758778583914276937568579632334054993904005667591968507245924585278709454883145385578089429800956041526401257801164876879927421042906841934321762304950743344268200200384155948272280104977383648136260648841365159629044396232067017941255739210041095315980991532475870029099403804326794705131944172967200261522313609787217339757418524235910587204659277134318935737708545084414986297357919426761769056468860958414905156537502230183053005151987839656948782409022923649671908121268085688757905833426806137236089408043357181277997641727447552628424846707044266104582154925390153526570959794922720518424103495929429711023283186534145779828020531357637025933050339255857887282824489183994728081298391373151254655056318413985627504896890252952866416613985641994488709844929887916438473240770303853162479582552716598199666802663790319160507991102352160144467497939399105877362918382228764244845565789925160242452630302924370102572335802318338956513141108362611295006855646574184053183156189204677776560928945746696463705189474157887282706429178940494365083319808740679927302211175944466374629563883657973591708558589683882480162735885138691443860752952122567113154772126762677425915502776239233759870713680875486302240292630127750245949018267883944972312971663063565810438289921133399032678106517360619893544864918524219521188648957788748824791715499055198341147315656294942609128467194801922924818372967446440772320073260736855122179946597078740015238740634761064390489554117558866105165376657003502727192942963910122123254849853594953747236196000962292495159367672210709785078999118038414238723781569418065802844677735402270586249299698886540466886395682411227889781814579344741155345077476111384430922506309446462854824268604805618903072048025757203962640703111480322942280389554814421104507427308545454890959857749275765126151662286035564789431821329080192082716614520968557440916239571747412942173864568895283490352569802801547784915060389978279154225711024504994943951384410879614379185115360976392307702864829053845883908232191662058301238159564993296712723636071213067235787097466657224521428007544199322418697917935719110843125083239763189905937247270757805603884229660435767128511277723143505692617738798727282530081453945102283025587564996329993760532251228482666942911200623108776795589042053045327146757488040256062783855607071546906402231436882417253972049393094122649746576753766326621731298063474747671759222202508348358964685588006024872796063761083876848018976735808399513101857765149169256593912523212287754303575234515747816589209671505931902779239499615827232504446124969932509517925034760190685348517018830330997461684331993333504251475813104221816125)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9318638540931597531098306001391984717091457945559113022590,4543804501660824354739020026657935,28272154979053443783735432453301206651937956965887644778759540716922354833,206047540632656930526934069142046424233,766338759660052608384182063930917363421957056382778580,1230497059876270985326176366282735336109624008226192119696530293045355902175270698638280965337,28272977319958174767947268668167484447899424409969357534653345782465281267,51428270719527079854235184121996947776887225767938286710832373,442483380261482277170003190,3107104340108631720954454289155740569033636207391180811928977268452746708892166765063425354242252981996780065391598910720,2169128477774836288903786937601,421297581372121008805137752295341578538004974334632949731233774850,28272802091830602048787283716840536711826261796571171996092419388118285571,84416120145513713441944645904632888580,1257898209957602933970867895559,160186253972428196825429833474640067854,421300393930573169209241163438415139420689527850243288295942798621,421300393734362845010541374638222515041723960059441616574483938655,421297581028734243096039536586273681282898765110078546304145177963,1897365582355610367903235648528132535573198128625069674251978141717716377522814317,21156363472118060096140336086825304002630926825016878074914709694563451075947815880579730723778269881040727983173248425967103]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 729738771319610255024956479468993493145291665144621004332564105552125478012184923994369756797192361510566256745901190269927765608911093986765874396381301182159325757933205800403899315071545505118302105685012776080216029147962435136523852928209296002516791009269617446043188633457925797745922077589563502015656687504780705337138034409901033392336809958552404153489293461776449991717890320936958291685284912725315609149145796341540223281877253536700203167008441218361961014596782357462758291588100717265879475655110533816637272570703446912514790116573082686611168335899622565458632515932039902540168428810784114437359387796468598213889998244325924305008253045167291977686314441842041363377535565774036113001188670485375883486914728100026465632266050135793053396054213452740315145224644515386156031545996903038761114178593017264005578574499544868334366254504456932220678236466478361266806645284582168442913771158562506243907634357471259552346644016747571610253470747758301064506334023192492512410912475600355070689948111040313743297613625908337069536644196412276738368532166698836289393740769735629528531241253603733802756529333574117774119872814302628569042638873627463971850265847338594171781119616930549080610678561480144268483036841724675501316996557592412947644610779861890660710724351755279694810947370077460911208954379714690374619999269541761922250213780136622810029132099827988176409798104708042756324375089641367879798128398393030570842667124855498728475041034940026626231276524556359557483048274833469080363146677722076807087169311329939066792963376845573726095612199357079918478346194714447357737961706257513810655685286021667951726000307611144936488928715792140153585260932369855035448810033776522594106271821380350656715725356272221132655868902066797083041153174051146471707483629319147729827926765490574793985241748496685931243336596941459291778961151646910558759051832408380057072971651993533320283635984600124219375322735767964932060992829680535879814365151397373659060723229968076575412575924268576686119101534064057855308525993933785829758770186572630105607387592829148407996370925723851247633079570315500488954260265618239890771680102857840219187503243675313729761791693322890655350736950785957460432458406773682074466359475285203781661708079034262115784804359439359949028722611420866574089267140766171449528038534991529991685535599106980212684338525427554642848125211422501567351728324618730646252395452878783506542598442208655041076913005595169129115117418059572574443654355913338013484312877166305808962624298190040746497361182272140305398522218394256821891633836674393905185522829551793202963978899937425811550289337361531056808330563097623320958581172255938755923816204155225496747799032925287817514476511266982791403288286055973738071941533091981618050482135044438345260349911968372975015741849160548331908202337381518413)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421300393734362845010541374638222515041723960059441614373044665880,78433376566199279135784717488564518426,421296576079443398738397083394338869073456469127776812928872103452,6277847119134615749998454732766678183914867365295129247264,6277847119134615749998454895045776562490017752902100467237,6277847119134794264854388482107487147954829826507832442651,231612340916202286326620551053053772454920414616797621505755960243587948887857,51428123599951869242375823029457869440685253400553837005520697,28272909946423597300732264581975824031776885636717438722159220133683445586,6277865080990987388526437170949198267255708524866740469617,421287938640317973252168781349541691504570223951861915432895430514,279557613334405051612015063262117628376066349242534582321071634134091615190918,17364500587135932562061079241260656685713781478289773436876555927997185508540834168711,3451282952444654578804351829680476710290797844919891717375828742782865,15543196618578566762306812664016516504652132718367957271486946928096235701570599534494,851200343229760772696073751237786094658587010566862190702791975530348366956328630996078601341367710269358,29420117934897926341495702948825709315438785405763774685380468097146856768752967229868936791823068890397206396594729798877107,12683466112048405211358053766461000880969112476055034330667839152306216064653777064417456355590143]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4012916217030448444407871330882017549626428685524459201093632990546820582873384159227537993466775930643915300657440480941304480006841171495266889537044056860553043774770805048617668567072202205692240548171257349098501380063559196294095329238200094124200916074509365606267548122572267432191981372172754080422350458088961047146560130328443289321447721846326153421169268712439170414598702552799501580260287488969666436148388922547431093923039284333114551832207419109902807379708096151303292807764795876306948730577725264263648360851488410868843051546886095777465677501259532532187482231125671703114003079301675751277590031861975960050983085461381441485197276313953701911844690154603596028057358637597231467388504333203785968686561803516705386546041101606249571995708588815895988227678496607236175758756026960401129890871181567097877035134674241558795926592500555164038307207057176188351593645903525470678526715615777196151891528831111302874044708688507482875253126670399780294967049289444350456780751349107757243821022047403723264421903522174175735264726837492141436035652844607724530006701790619968008682247675908490313441643658658567250192825127299227341265761759308116032900636752191567633306225958402309456918904418598192303203500472034451436975161111438025180294661758139641544704914889710931489672405815655432030098083492612992911366568709557167871351136700762850373026362366838943098267916380502317788879594654025463845242392970059085540754541585334481870529830105831032461568424429962111966856396851766502767027316599571432677471874531997843630530268042621959181660649838410694859489409783060642235824721747079805651958991294633103736783504961120649323221795463097111147458702981191673429291757933955873702737207754867618760588463359467394408133134045387102410462442653483113462088331568218928050852122507865973331227248928652362026987014435740009044480104405447473608228583802540994195064435862318701621645648464177305409430640540986009027184356760242719507967829066595355533107569443727858263608172020555510171214678164988423876605538183766876819901239165507261003077088663121480318984174395245511112096320169694846176321887373842696142716023992379420738113749150691705643783048754222160319103329529964266245674205744766204724236472174781327631400693959019251383971205238337711723340190113270986426247862378425345300286299263475897967111762780210043187819888652580072949691891131026557770263162475433267783889792329209611885995113879598238825634426728356848354290843948982902664224862573013408336459590019106297554273569222806767501301379509452806667149414135909303583734115130376995775447861032793431900416450260762527227537116729891676240389013143621543746424721866389156331718924878425462458911798270270150402160414739395124303544415691660795840373357261555290490838303306599942647711862362422168260)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421297581102353893991588950948948576806216140454046908019732005127,766318296228415371392054624040843985366823671037706578,3060255485076772618114842804563,93546854799279725162230951020867524809157722390868,766338759659987274169733243745932395497330156886180241,766340221518588974749521998126968195966853029073142162,275659882142562040134189463,6277847119135284772354410651460924255462308096056631443880,7870416793151525603732425051783596,421299188530736861124962178424237079290723080750660670906176389552,28272909946419579808487078675109273817080837482245725008323091882207855034,28272909946426611069700999217309176077449688430278868854115006214663291359,127329866699406474314755466187692591544622794868742834198216494586173028613634865786503679]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 44532875726201416365580631694521875617535989654989412170636063025453418256778847698706465345310518142203886602158338810362641465959228682703828366765180151737082822531454075798037144981372149615057170205103906864528567907141557072317318197436683165918865466998944076338606873012743748385096879923612028057248336585655426104564218602819514757976333606877759936006237213179253361085888614368909766919454189180603254996374168525513494220902559619682372611872052404228984581751576946691920884740667099135128147147352952332091122665368085033941613879646754328266661785548085693531421087148092640511449324422137766823882178201864937955146866486105825870716274825960315939924376228562084940154110978398898265831305231288832234783807541895548212563178324655673612673288821688061218492862477630364320022808917248529847743578623378628325656695443330929686137065242411770736420026531027414210094007005606913741675923551126146741785046109750306214219644674513176684448070645601813240490869343900945185921849684673206372805998039519554840540816654587210682202416641352170299807328971845382072999896698247033719403040654953703062529406869686940957593750112879618894825068192074047290813740990147174537955784900839196894345136806231692726164611345519836942155131271528315705424876841042920344315320534834555127078648763807562493785811583896156356180470560223431306350835244560091374431809669334919923361351198057304109393769496974693292283845792128810367203426501363934265457482755185221034509679081341100717930245170491338115876994778111303444536652205433255651807238298281181049275061143985617536593210984967156116678036393231876757188411064432156802781216056955884165156827675199101995432882549302996600155364835498044410719017147972916923357925798494100427751517495064676640259104179702033282901414744231971367864583837224641276496731225855416453575037285224502880132588135352777970763357472809004754331837566509279239741512958886482964837631600837755301366165479509051387146008002356081093064083435035392928089556583355377239254818086669486035397808647188821973681361826061251584552257223453649089605268962350407182200639677863538702751658169603551416330091624292178623057567084690768376768889588496450734786090979698096873407979110578192338909064582447388073703964742612142352177773617460599591808679240629848445543871549573174985777105182823664595955816969191521957153269114003946058974587360150697131830801734485718884461488771715441587457217335979111149649373323504036980636644351589886416455007439164042515081281045615288336455807545317382251321709742847235806888714267620767075324422819770598465218934548158058618377966069205150648008053289727121365984957419055172030635754501105951452683797936427630797275061025825533199494909219869123892499496765182415544253077314344681984468027753774160977746985242536027669685429698780098123696874469574666025109)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535573241531253212178801410803,421297581028767169631847002545159589164347960486310320215797678839,51428000985348669925073873134179834351563095358910133022639004,11419337354883166705590967667023318557662790606,93546230378414166304782988020755890655035554939857,766318296228415371392054633950409076321891605780841426,766333278002904109805876959740488374374240192505988051,766335105638383005851743487112899437404941028227957716,6277814192599700341071428956079548740919949872727988782037,93544713895070235765720812955486649263504332571606,93546676589324768353361733595934901560634290619351,11419032457894315889370216425230231281568465880,93544713895070235765720821419590916217177109840857,93544713895070235765720821419590916217177109840858,766332913207510158873379726422533788811786835698533339,766329989222850261831815320393665160425090185411576796,93547211785431461605377068791517470245677268616157,6277808190575888734137968471552047954135362670156001461214,6277808190575888734137968471502530352564163631942150276063,51428148101925243839013713121077447457407133716869811619120096,766318296273044087038061579708944086328945656439653345,6277787238488415958313733103526286134387868943809351402466,51427535058802432799426266150707513627571403395627795462112227,6277715402759937869773497556009390882234395807619730523108,3451284594935957867738614274218824732583017782167704374368753321133029,93546676529435071775276564026380970652643085403110,766334740262946450536660261114614188365591572787905511,421296577035831374314847125302725001971521529600662838201434915816,93546141175433372182290421877882800061589531018217,766329988509155632758426169295751779730985466528678890,28272586348074149923252824439809886137681548914646305152262638029855769589,70000501418391191382480458409453847816054433926173448413436036143598940807305392900956686038099543039]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1117542901655656510742851197970680819405985051095645185891448161724996109584773851992458621104460358136928164740860196672122081522351177216982294185471196329215301720262921159961629211970412968610439913150614375115634810965443757281061723589231139859823196776853439704533835145379223287670623111974897537072396067887197151952007368660315366348597415411045386304143173745103941151514095245825941291221683091239275618611204615818262947182502186960907816756395494160270647287511747010834438246692398588008337123998511883363914741827034216641307693650435802946179418291232530781599964908776404875036476137940892894386349464951392949675326627237271180331509618414095113190256641420984113958777900768081288349656269508616561055091422222149170712182853564376791175196486990949474068715014157256943958430342548484420936386014275486304373605559712468072358648745007817234290679339672882763461852642138904360930876394090523348681913242107132132939206939330931771296166107728761202201137120470057125563652667161461198060118051919773434073331959522048132147797491592128803137111004878272599615814805296358587654164104825059408464826197375175963132462408491566345437076797459334455288310422553390076786278307829196908920997239227440259694948958652799439688971693219699304183967413631659910412173212190983054280751701577804359621190985582533053898575481342171847463544797605254432809307620809345709846194881074027567359199687217800586773360431690736376445457022910896125277124464177530855032974824055966600331613083171088125227820192224883852705385636331120266931403854455444211527796286577308143134011452487825961169886288718706568623210158646357839557269370818906658676071711789929273998271340194376895803727887678431829936798901504926102268928260400855549817622530247543780280060452562552588455119895714876042194525146662427468690306632033214413591696610986605959750249354986823451179516811921000036161700238636603755934912732750542204837965764264177491582654360231865913075825433353028941679462882778838043756181916134112630015823872887383834281460966102921262378629202342860372389417800236914431527898065648495720249879235524308201335431414475086318362338488714514327338946311707463258873532336945980811374080425100191017159504612101948385763922226855594056029360236925545615555208139586841413441767630478784744431542955253248522932725154199881446793031510094046223800975065358667337324734526570252871436200315553080971674981978458645466181810735327729011904539642755237170625818228139648845349898373178210418917648610011547514956968113208197365822019646314688223585548658275196830185533814355595780271777994020055836378473731241500072988256457451497187239699194678278401943116902712381799171790574617108206846351048811799348115740157974537772957113892475595817897849153629890095038569877006675239535802639061811627329741722202793352987809875489607494285646665547131643668011775107163139645729009775569711832314295417985107524)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451190793341484836884690150967875127235880913094059454713945237373964,51427363371408446941532989400999568647308014727217935119959054,766318296273044085708671275129596985870635057626366994,6277679482703178722447700056605484002286140979412943127893,3451258260233685680052864597184497440870961386333294579127105633404250,766329623133740852191593515764461874800578951093044572,421299790715664670765195309504828278139199085215412972077557499239,31436620939409270359409,93544713895070235765691102394543764108109734626674,51427535058799509528515438042948293089322305120502949774509428,374785746981441208491033977,766331450010803852697085843011416209661331259216250234,374785746963422411935237499,6277775275732718847586214129725038284172855823028987512188,10385851611652392138856957937501565,6277763300553321122906821151633546664658292289484648498558,628634167647023012543292486621351192772107784076465258894670054784,510157839519896177508134705477221956314237010017234178308615914883,93544713916851630480939324296980753901392108078468,93546141175433372182290413413778533107916753749381,766318296228415371392054624010619068106321339394442630,766318296228415371392054624010619068106325739051566471,766318296228415371392054624010619068682865656192189832,766318296228415371392054624010619068718903249304176009,766318296228415371392054623992476473660648935450461579,766318296228415371392054623992482967022649276564555148,766318296228415371392054624010619068682856860099167629,421287938640317973252168781349541691365885877308479189085753329038,628634167647023012543292486621351273951265009180381764915652085135,421287938640317973252168781360177057191495132050454733715253020048,3451190793341484836881766656897125934641923817967928658012674313471378,51426750322304440094258884443299898402361800544432654337754517,28272154979053443783735432452899793241019697477037738220807393688280417686,3451190793341484836881766656815416291355355624128593628143883056104855,3451190793341484836883959400132856181553899292737320938518141584852376,421296576079440403756077558277350330290911333922996255419700495773,421296576079443398738397083395668746235121064816908695531706271136,1629771031055983638871610569227199444829696857452084875183813957502464194512088668163474408867,6277814190041448054876789991775127610524139313789360555428,421296576962175796419513761931035044834724187198574374695644579237,51427633132535122014717815440709569231887111135332667961525684,421296576079440403756077514715890452427648347119611419897342870966,51428148104906341536117808205457567148175258243409043449595323,11419032457894315889359334468981774778761627071,421287938640317973252302645740338624954335958410709619251712935360,93544713900518076868734286514843381971911691355588,51428197016055776579178295732187360666844341373646327636084223]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 44025528045373807377549449628226639895635841295803206571875285747266682539969947968851767714150721939758682061220738478760381159369891032370950931074335355087978504822125659018385415369051158005258075490742382040228767159878092309630022385615551433609288334403842394253156928192999023400753630021232994974096805253502462523316405138784690580455648637518748611602357464861760448660707339165506367615297774705514656289718535134407638506756345426968682577528328640880816692324310243876478228945800042215704295827666829693725246791157000151912779371588074018801268862268883973401497851675599805336171282395298873998346744046689378476900364089643153860637611798621999950616290145089463950146639460401626648165633992710937977438140830117270593802184946545172634754570800131768275227104180070344319953059251124003923026288262066586288492318256818312394998714519924872260053617416057235461973184285462517172270797050424545128596427569769725620552780627742046376704759808120252348466000189653425858460452692177748176983036349504156138790410298347045128341057532426320451259995488107239917960300289514457248211346562558050714381169976391691554869359056161569191194860399097219987126763085877045967437665788733542225950336317670970463454157405908708864580909073525935989326279488383688889544071943708232939276394728826474127047521882632992565085431903788638457179269935199438959304098802135690657465574299173382299937965147985287600813770510364923833807326556119161008191490752571137398088896454369291109424868464924601488905624323590618916165568213145564286673077343711783856265484112593005762417038920311812541929621881818442971960734891162814980463398343045292732102167336046870655225048487880944006662747145368682570681984031020363924632125292535783748020357303846186709434796907154893067933982469828547377749864046328917801209795557554586244509995885307781421130238976697858894764946472547062055258197387518993203661675768585786319042310176318494499991990618649918405986218699290708184407131469235005506162878112821283492829748568820319525450868235621482599239324600047817682331487629502473503997820362286391178864898274497034142338388154638375064736509698757466684149556285399198145365328188324034607989060807570778577895340957615727242052818517716761107678208744833598561846531304047348342671862559731706421126077907094021867706021023176540056605134618917001790725315048434860047859497897935620177084735370949470354486816562695416217835909812176883937146204010233501667611134016643471275110396769532869813544043336921037470087145997573455006298403033471099165960843918254068542291994759336975787309017744606865711094170500883332514698846016946343738122492543075155371272290684610085759889384818424055221106671615245156850061373536760802419324671616787693815427181699485552158349555768381207272227898135520689301099139863655659842526075705658135950667122632985402218729974395149998297517328300331087079971532627459300616305316640144600101805561307021650456128760021261526676783877410493712606135664432058550024548059359656)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393924860582802232587809383389824640501607]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 360 s27 17920 (Replay.Compact.unpack 360 17920 2687353739631256555463720139538432843828896284139482173384839617385120438492177683912791063480885704412734339237568430650900755160527476607583597863653809780364901423400416126604024493257759202973806947026653565103641962817065114372012554727178646572995952978946546397253084015625695841909256538968008424520051121344799228206109755311878934591556393659898403493980415718260315448595855488137683044257662482601018437557403741876312517680548507171065324595517291780852345719298220467648338184877991923389593028422732379176451796817079979413455618519712568212138475847320606294202052883026052674648522676029947188204834087184174916245263731678828982275642607384897037784652978702834924792073327041347326281544033508179061215272298537962956846771049336501643041933126163768384176063620211325402042919277531250224252532866160482435189941175783050184730149127176356621144955175611350242201312587259537990853977351577396379845567773431167046844996519933457939024588360339609511668721337909081123586627285404220930394612336043689690212637439623070400510368961279102350230068932818062478337382318957307608637255478720548458000283108749297839484252770382849259847232866233775822571333942145226073567739800589112337182382066169279657821839428156247389005922119295856291928094725497771296101488990553272325613389943005531479724419615053561300142975651579818574308745066897344243436229051002547299913896300507010769673844932823613381052682388806846551437409104993067256445786978292219967421202296693785315094506388892384404156286656247443789815186065713917419164058875169135896896263758291717275010088155534619532745644407819519506592074181684101871486401701903222082900308657223100776394700974958451507075060431738647694540958739236111795286712236987455846394204448309320377092243346586770624331217283718410390853444059938022825223198671086528184763994477602865918489921754857724528267565274211081637489693426718629391509796945398496821768316473064937044159604406893414397)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329010760723539460480738783882524307369213164755110330368 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18279
  rw [show get s28 18279 = 115792089237316195436329010760723539460480738783882524307369213164755110330368 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436329010760723539460480738783882524307369213164755110330368 : Nat).testBit i → i=44 ∨ i=53 ∨ i=112 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329010760723539460480738783882524307369213164755110330368 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329010760723539460480738783882524307369213164755110330368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329010760723539460480738783882524307369213164755110330368 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=112 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
