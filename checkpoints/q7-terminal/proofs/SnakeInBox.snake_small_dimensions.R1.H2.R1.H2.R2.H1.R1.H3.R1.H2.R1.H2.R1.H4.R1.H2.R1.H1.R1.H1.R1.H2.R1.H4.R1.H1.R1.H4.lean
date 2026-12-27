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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (.fork (leaf 46732801122323) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (.fork (leaf 117108525670547) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108525670533)) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 87421443301523)) (.fork (leaf 118208171548823) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094446217) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 85231410240267290920763402)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 34636831121431) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326811) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528744465)) (.fork (leaf 87046201075363972919820304) (.fork (leaf 88521357631641) (leaf 88521357631633)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 54428308889603) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))))) (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (.fork (leaf 94019452690563) (leaf 98417767637123)))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (.fork (leaf 55528088969251) (leaf 55528894275619))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 125905692565667)))) (.fork (.fork (leaf 125905692565637) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))))) (.fork (.fork (.fork (leaf 26940786663461) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))))) (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267570048622602)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292645)) (.fork (leaf 97318390292621) (.fork (leaf 130304007577771) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (.fork (leaf 103915728511141) (leaf 130304812916909)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 131404458762415) (.fork (leaf 131403384971407) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (.fork (leaf 62125695639569) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132503030849681)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 1515577)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (.fork (leaf 136902151184537) (leaf 9150418326558640242840)))) (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 103916399648923) (leaf 103916399583387)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (leaf 68723570860085)) (.fork (leaf 68723570810909) (.fork (leaf 95509714830349899919622172) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 34638576148511)))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 1581121) (leaf 106115691389105)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115691323553)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5167996939) (.fork (leaf 6107521035) (leaf 7181262859)))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 1728595)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 48933972369429) (.fork (leaf 51132995624981) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437)))))) (.fork (.fork (.fork (.fork (leaf 119311307530389) (leaf 117112149942421)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 53332690034775))))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))))) (.fork (.fork (.fork (leaf 70925010313249) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 123710025179297)))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 123709890961569)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 1876069) (leaf 59930162520133)) (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165)))))) (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507057856721) (leaf 132506789224625))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607229) (leaf 68727731888189)) (.fork (leaf 70926889492541) (.fork (leaf 70926889361469) (leaf 68726792364093)))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 140204310388959) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (.fork (leaf 3178765) (leaf 3375377))))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3391763)))) (.fork (.fork (leaf 3490067) (leaf 3178773)) (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3424537)))))) (.fork (.fork (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3490077) (.fork (leaf 3359007) (leaf 3408159))))) (.fork (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178785)))) (.fork (.fork (leaf 3244321) (leaf 3391779)) (.fork (leaf 3162407) (.fork (leaf 3375401) (leaf 3408169)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3162411))) (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3506479) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))))) (.fork (.fork (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3391803) (leaf 3178813)))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3227973) (leaf 3342661))))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3342673) (leaf 3391829))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3408215) (.fork (leaf 3359067) (leaf 3473755))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3539297) (leaf 3195235)) (.fork (leaf 3309923) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3539303) (leaf 3391851))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3539313)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391859) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3506557) (.fork (leaf 3359103) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931))))) (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 647175)) (.fork (leaf 1695751) (.fork (leaf 1105999) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772)))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1138767)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664323600)))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (leaf 11274936360)) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 10, 30] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 0, 48] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 4] (by decide)),⟨(m.upC 36 0 [44, 4] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [60, 63, 29] (by decide)),(m.upC 61 0 [60, 45, 29] (by decide))⟩,⟨(m.upC 61 0 [63, 53, 29] (by decide)),⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 8 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 15 2 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 0 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 29 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 1 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 1 (by decide))⟩,⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46182978195472,81369497767953,151738241945618,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,393666775060517,464035519238182,85771840229415,94567933251624,217713235562537,94568470122538,367281180872747,376077273894956,393669459939373,376077810765870,393671070552111,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,178140481753150,230921334984767,459649822396480,477242008440897,512426380529730,442056560644163,477244156055620,512428528144453,459649820430406,512430675628103,477242006474824,512426378563657,20669894730,24427991115,28722958412,398961164933269543421546574,55572861007,58794086480,63089053777,55033827410,63089119315,63089512532,63086891093,34536232497912903700567,178141555495000,178141553659993,204529834561626,239714206650459,239718501879900,459650896138333,486040249208926,521224621297759,459650894303328,486039175204961,521223547293794,450852653797475,521227842523236,486039173369957,521223545458790,21745864808,25503961194,29798928492,21206896750,56109797488,59867893874,64162861172,55570829430,32174977212080062009463,195736426352760,195736424386681,477245766996090,490440443531387,543217001664636,477245765030013,490439906529406,472846644777087,543218612277376,490439904563329,208932176760962,204533591281795,208931637792900,490441517404293,486042933760134,486042931925127,490440980271240,490440978436233,481642737930378,427975384820241810414702731,230925093933196,230925091967117,244119231500430,525629111111824,543221297156241,512434432610450,525628574109843,543222907768980,525628572143765,543220758188182,244120844341399,239722258862232,244120305373337,525630184984730,552018464051355,521231599505564,525629647851677,552019000922270,525629646016671,552017925083296,31947657377,33021399202,31410196643,31409672356,31408623781,33021464742,31947067559,31946543272,31945494697,33020809386,33020285099,33019236524,26577834157,26576785582,3664450022650534889795930886320,66311590065,67385331890,65774129331,65773605044,65772556469,67385397430,66311000247,66310475960,66309427385,67384742074,67384217787,67383169212,60941766845,60940718270,56645750975,302267762492004626020765888,274910391472321,266113224184002,266113223659715,266113222611140,274909317206213,274909316681926,274909315633351,257312835670216,257312834621641,257308539654346,556419732115659,547622564827340,547622564303053,556418657849550,556418657325263,538822176313552,279308438048977,266113760596178,266113759547603,279307900653780,279307900129493,279307899080918,261711418069207,261707123101912,560817778692313,547623101763802,547623101239515,560817241297116,560817240772829,279309511921886,274910928015583,274910927491296,274910926442721,279308974526690,279308974002403,560818852565220,556420268658917,556420268134630,556420267086055,560818315170024,560818314645737,560818313597162,552017925607659,552013630640364,30507002302834934255472677865918703,2317670402008590994683928187122,3723878398533908715133967536372,33649887875507965694198,33945864616760112255225,33946116849130403926268,374793864665728548109259008,295012731564574974149792002,2525699939344351588941450088708,2476109802223759500190707257605,309522645737434884140306694,3367337155829698736959615799559,30506011840789485172599468301488392,311907879299243541086212362,23909610725211147211019,2416152845,4026765583,6174249232,10469216529,36780085523,38390698261,40538181911,44833149209,3490025755,4026896669,7248122143,11543089441,37853958435,38390829349,41612054823,45907022121,120960507810090,129756600832299,116561923903788,116561923379501,129757137703214,120959970414895,120959969890608,411265404080433,411265403556146,391706724319651455163306291,31289353326164871090484,33650536567599693697333,394124871286943072905269558,33945864629959086248247,191337842970936,200133935993145,186939257491770,472847183614267,481643276636476,468448598135101,481643813507390,472846644646207,481642737668416,226526510551361,235322603573570,222127925072195,508035851194692,516831944216901,503637265715526,2525699939344351588937154597192,2337514919485463383937099796811,37635807919851809476943,2079965361398734984301899256145,104431063378,116241502547,111947714900,111947911509,110876397910,473913975381508598435877207,494455678061052546466845017,22068380863841420033864592079065434,2367220645020199975997378335067,2476152119350389026202514690396,2476152119350389026210031047005,113021456734,1911606725867492890238977347937,2337464144601039569515252420962,301056917940763964056211812,2476164204180808097877741506917,3793203039553154290014651683174,696978715322273208257674721511243397075305,291385511383846930658562411,36750364204313750999405,20771653705709708026163038458679662,228513546299462681098326384,295010370147117758516138354,85080409585223917500413821525277938035,302267613945190947773813108,291386101679666085457367414,126291426936989628764777006963582243193,102823137659,116242747773,102286266750,113023684991,110874038656,101210362241,30550979072081988686212,30551231273664879989128,113021522313,83493360010,478750269027835068952154507,484784271504135513069195663,3723878398533872666537954611600,267197991683150166724317586,3819501137640591764,233350577761484703129801109,3070237586602510439716137669015,101211738521,309522350427382525748711834,37783490022612003590557,267197401387339808018534815,2535609513438380717716632736160,37783417958417406103970,307095643360032216690594211,28485177916384302305700,3783299521305122794240196153765,470287788290532664729211307,105505984940,20771653705709708188292620749050287,32616671994013257273776,36750364151517326021041,470277161668759962972721586,67797605706495997883648211980384342454,3070244840157428127491185906103,302266286590364541470970298,309522645683402684265075134,20771653687573164220604610439745984,3723877189608053071708579172802,170161387157184808187556202357419348426,70456386216624327301416111297609929163,102823268812,461828407236833154376339917,111948763598,28883300220580992939598538756723151,301056475002715806500065745,309522645665370692764242388,37783526058004213338582,83493163486,111950074335,102284038624,3783299521305122734857978089953,81345679842,20771653668229170118764887961440739,82956292580,3525797111177821447951515521509,83493556710,114095002087,102820712937,102820975083,696982703330798930958198791397331092312557,99062419951,284125610047548079492993521,299846219936483630902153715,295012731672674566863458804,267199467422737639361155574,3723878399419406515654096589303,2535609513438380739706865816056,32616672055589132177915,2535609513438380752900200043005,34536232493505190302207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2123285999179008375386896173639550290998548173562223051389022715667667858206078938489235308493563913152784074378014615539922753647250527629196161846771525375189138057192374004491088866795466438890577314653534198301662686316686743201063950067407837162287439189229899325268005058477598113056979072669832717328039397531869983628244540897656138508583880060536232816437071656872916034769107900135865307838153116770437704106395955461753645096649992076430220177298774167213704220294241309744671348984115500306967160810584754454370871591230390538628054531592935669549929254591132158664752475201615346234279337360109519860492730397890906473450876586590969956473416723490248395718997202112303236697532325926790180509570851985155030927961145722961576627668295970963125400091129955659587366472286361283427355881946876513755398404272565113634196835584181493311083512845192847929088920865189985149429050399214320471668416631133404267711846571591334937530868194828092277745005239267835457545277707001972950796278048480751122970079256223996796760576668477071468443926625023819746206907177197871657898802430561381420447748628720841171552361420446395723097227387634378556324032065812624810950300236274475513286066253787706005691201248723129772860922117356765664572336743956166384586430180682465348458902946095163088189690548076299641253181600566814212880149912393935503272955593696981323984535440814399081151397987802235081499693148475584991399381033919093559117255725579760517956876004381301242569244633823535446526093044148311274355819037521021353101109347293597618018795780282268787290184863376692754489804964726860673017603731695930275635162855810381481045385347409155759100262277861564311895167567760471146030760598465691663742615206945201601375704008101344407702278386245178999903244114921058870500711583069367501715400714510642708485973028070591728949735151539073845252215897848946953268752817572046818907707841327974685977894481281610607218149260936454515265471374023183050500603878768223824713300039739046493266771570251983317442113375361943803874586013432013083677916878937713313757043659033735199691030152349267508763491815198595539918370850430085503196008326620873436308206636211150533030085977713881055907820188814088304288301093517297894583591844692101436250653523045075412943255022967932896129258811484662929973087135807188982040773766349561143233326928809073139072541907544914452257080065076525490776327351189047330930192376481228753490811868443636036102441949806630869096713214915003826967092170351279525699225470065862373188841998485421639619368578041768923841291553517684120211332897935841093137237954810422070926594467425294164987220337049623870520988202893615235187772611317684290952565517458374416469408948157306592896360593533477712650547544314991178663366242533305179409907936443014727084951904282428919395383877478407490435593394784078075719280433774629180904606082230066142531836352152002310876809593239417764517101648027807433039162737265041881128262785425932159360280699696790360335864666529506535518262391224171303690998452023030647369261580497921392283288985649956611225689862835928386934431337830171987534873112573543523947767559383429641538415999342239383058724478593561942021563784479156495464785892650717804383277542849184786798550472117649144542282001492565660098105315408638356325409534798708723704347893011452112635209504584148141334765765629835191389584362060550030634080908765525825786682665707382291167358076151614547761506834909685593046760800621771062556710583690620469807689861109327369442220976803353698626562478945106782117573787096114969132079443098341918594990721148468232392033226911333009211875890135809344378250714757657178133335308852072706462849698422718072357570142364711394718534914596969370113641769273704282201846020525547020576450175547015699715718122577928252623497050158575004854652788026132656534613031513969165114266407359099848977550852245894187680241636828290003160057112163918175776788647545044284615190666244600392694253912989511309317559005115061234530805622118203132738787830534275332928003592590836902926707998915562739690926512467486607150380032114094939226867595126127312920084749297423064806247231705589423263681550345817171116529151449131138660410843895919089061967231486810770301846362744867347067472683441646593129112551843891169191628353066673115668336370466008349157682611485119035206299815733427186803377157952095770856512230097247418896844002616275084838436866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297430878405763610013012480,3050428136091370625695795515905,309522645665335495506235909,309522645611292299977789959,114094805512,207959003208440487017452043,3763492480381408740881655829004,302266581756288516842918413,309522645611314291016176142,3733781915305984538622387294735,2535609513438380717717438042640,309522645593277903078920722,30992779768966474831232562157818388,555392668548685884668290331002590109766166,33650104160455031427608,2476152119350389026202514788897,75729922594317519256485578309858745209281148339661022053995053,36602664210315653419567,24501695552863879513411458949485105,23203690671332491853376231406244403,101212262964,3070237586602492414317411734071,29856974723800339718400574870819384,691534861659828491453551531119000725000766,3723878398533908730519077163588,25151356598886822673028006196384327,2357267558304590876233798455880,301058836456188620449813066,24989077542822864908519858592584267,70456386216624323759461067773664432719,30506011840789780536712606355067472,372358007887384040822149714,115170382419,461828554846790351815905877,30992789678531565876414272769593942,30992789678531565930457468298039895,30506011840789780536677421177147993,479948568225676996370371163,479958604479581744309408357,70457359891139638563532955323616924264,110873776745,115168023146,116242682476,3080135061992547499192057729645,130087472816109308461992601534741739686213767533166,23204007592447390939370031166296704,3080120554292272171703679980161,2832560357779561272978568680079,1938453072505124126963317885607733932200592,3733752895034952956850417570451,30506011848043778176258150432543380,2535607095586705433272448357013,24502240263406274219370601326875286,4248764971648702732978275488407,30506011848043778176258149627237016,22716853402797709424417319644861082,22717170333583424789525594194350747,3783299521304960605267365434013,25151445798269497118827035401425577,114097164986,29856974740725743986936139279012540,115168154301,2047375332365407694500056957029573159162558,253228318989209752806616308309103350468,2535602259293131190784249074373,195868859424670205243167435,83492639436,101209379533,276870283918123871910335194,3723878398533908723922275439335,3723878398533908688737902826217,25151356598886822673028008880935658,309522350535497500080345854,309522350517419321306485503,3070244839271966393151471260418,3070244839271966393155766752052,2535602251470738844641315820342,3763492480676610742045980365647,3080101211478870072072065389403,25232189124438297957444504305406812,3783299521305122734856098255787,28558900509164714133691705498047405,3783299521305122776637540635568,3783299521305122741453168022467,115169989572,11419108685132595834929011545597840616626459634,28558900509164714133691707108660211,3733773447659456241663342318580,24015403004544226548948421135438837,30506011840789780536692826153063414,249905248999747463862172501622948336632,30506011840789780536677421714019322,1911609144309572047242594391035,2773092081588683954088936248319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 570069058258403836115431758220342001372746791936362773607035987135260927299605732917841396379835004030858967309071220764514456016468381757894566568396356795805512273993460774649926435831574837610532553738178540336961056388279550372345765846889305831721015712304355924555559980929284837046764998406435794074505840019087116356457337176549339473623566803992742682856296118601916824331002776470882902483073526355439484325204275619874936051712620778613330441023164589616439373698744457936356030543740567059979559020302915391730737815160485965830361463529016754848600650491333064261527048412736852788896703262471501833498998070207550333769810383431189305772986050547773745861691060939924441337654480065215703736001362359509978439232623914601028147399714092282928984557410896917434103119408632907853327059206216273395450735139643240307082235110136122881521234374943005472499355320782270668467456579509941072290683636954692307970843411762984073531707092809935148031319145838433821026027095896818239336367726286750144468169145667651703641840787006057726272940779955567908342120327623626503705817200206724977043622970713459875756745326693999545983425226057330627127063188543939137394058937955665847016420408791886040948209369501741469906722627178017199543925834808039701228695665870595290981058307014915806218242992544512347550308207680625243753660555713391380785154523234107609451657389663761686497746142033296388510970406950808052836075792045436092591259403880958409147110479638720226162283708402268007653501660210880876551090499601056660054716234915507266427043386230469975098096218708600213344652798337455244982710157530055744620745580114281629547154681667991698995701062574045907782216933022975132984153711741577255003327716617728724938139460017527534427084715661516795278909800286401755753927104963936998157293826616726387333985383605981695073326093341974686929663757056913994150989956278760418351791845993389880044927036036452529600622055402732792359812669761533815315691512445813513129396101347853795115980618748331764588602385183790845192784865187533437981397055438910668210825049916843341206998355499765607156523672774612918025824206468985290019905477912871149315463336475692211063944532778068932072554461209711785798805462121919986991843271970388562889720851872766194504815147787071632298785458235112611738196993972638198236094546671796845644076191132533416832060702418083581593385363591427245363721781566805802079256057160585984379289426073855780658201202192385359528604103804137781145607066580450133175948034528166720217863572966391721146567910744314764601824649710882924290159672102811688319118572868862573974560093094579567212475064049213760066076258288740363711377215733638705834315117936765892982886712920612988125900477585127870136192083908321752745753287331862333120683666141634491193859958503532792288576244178290458980017689338132106265840691077838023330938604947099051597902103001120367012455761664366048315299729827935108136230185818147040345951390499185253225324075116664071910784142912890928100845746371687981264796333369958385381886394518317286466522663255767935225854811122221950979854637410020612297912813795726951392091654006369322674132693646492118008596831839655905314629054663661319246314421617862)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1393934165665600077505982854656433971401732,3367345621852282965716307153925,2535607095586705459660727424006,28883270503974387380156560709915656,2337507665930509660763399033865,2060125676673734074760981287946,2416735833167861145130045182987,22717170333585490824875045145941004,298640689452888005488022541,113021064206,3763492480381408776077034001423,374776154674522877107835921,3070166259093691429063660082194,2476177510334501825987165656083,3723878398533818651929728488470,114094019607,113020539928,110873252889,302259202175810550217937947,24015403004543193405155310282773532,3723878399419406482655862363165,251480184924657299323393054,309522645737434884140307488,4209129124560900398920001328161,3000909317625070300434263118882,3793181271361012626553895588899,116241765412,30506011840787714231125196656088101,4159633293247878345022501786662,85080896313544063617944993504364598311,309522350535497500080346152,305895129976429694563030058,34831632655246777521196,3050424501049698372594478257198,111949288495,2416744296976998214634350711856,454574557099129818909021235,84413117695186279659306161701256827956,3793201823100090208032274453558,10385851611652834860714722671236155,23204334447303388507430738125689916,489630011036498777707058238,3723878399124258614864468776001,3783299521305122770042350179394,9317956058027188911068416241286539404453251273538647954506,32470161148251430589516,454574999821002989960434766,304682956502802060767794256,3793203040733890052314860622929,2228553227175809090343743525970,2179007819572186580172700783699,116241962068,29938104371886057809117016161915995,277154422952952319776017004200585204832,302259497323733325243651169,114096772194,23909826915584906826852,302267467254038449236808806,4576057476125529192,295011108088938300936131689,33649779844097590301803,36601258895891119215725,26861378024972473799791,23909718829193849738353,2476109802223759500190170059890,34684040540910610682997,33059484033738884519031,2476113429001218344082526770296,3793203041324257920268679124089,23909772878986988360826,32321614270791040504956,463037037836432223131964543,37191554706249824998529,102822352003,37486702611429177889925,470287197922664710911759495,459410703171527897864082569,304684728561435151883965578,33060384698677232178316,3773396000105323967916474635405,1911606726310358863196350616719,374785156793719442012574865,3783299521305122770040470344850,6277847115115664653300059952572821637145219899090762339475,468280382616925646485327670351186534470805,6277862078334847772246122687904876393734641631188842058903,6277862084547166471115746995892175700523610021126026433688,6277820169044021992850682690402277021905557128886659454105,6277862084547166471091155791142796996256827287747446576282,6277862084547166449313084308202735334600852412114281043099,6277862084181568032528373272420398769239055173585238103196,6277820180006622480879902536368875127972315598687365895325,766338759927525437819781166229451899287581683938104478,766340952179981434174158471756700973712111167836918943,766331816322898932927898571385139090948446458863817888,6277820174524876162076278207650184384782010792761118561441,6277772283674250161570828253508754305305913970693401613474,6277823170969500184008453402218216022860243840978386293923,6277847116212326213521865251390515246441237883777170412708,6277862078700446210822862587410381253066623235919199999141,51428123608937181442430795665179777457360983547197684878546086,6277772278558369933823858992057678574743569043289091216551,51428123564033273360352405108170675216748487699835763782194344,51428123516135114557072113777808158861974439263726147066008745,51428123608937181843806093625708472627104575742327286090044586,391706724409732243803739307,6277847115115664762194405457047339349251488339450786092205,3763492480381408751883483223215,32470161148238543099056,26861594246142497985713,34535439789602838222002,29517817271173190390963,31584104809011551474868,29517817253581004346549,30108185121534821668022,31584104822205691008183,309522645737445879256585400,33945288085635041662137,309522350517419322648663226,340930363831955191593768123,340925640961069163683058876,442485446296811935570007229,360275538129070280194495678,319167042135229309839873215,324003336069812544786797760,355439244482743809409619137,423142632912737698656752834,423138205676134613663028419,308303831273901293110203588,308303831273901288814712006,253902021312832249476519111,406213243949297436000261320,454574999821002981101966537,374785746963422407639733450,3723878398533908715125376586955,3723878398533872686328894493900,8600633083084024328786146398639310,67796956609947007405797159546214552784,454574852247050402700891346,493256788495342665231176915,493257378863210619048629460,4120007117861997082942353642709,4199240116079611945442727498966,488421675800973269150012631,4278463445251997265129083442392,4278468282136083506145896502489,4090301392622498481251604567259,115167761628,115168220381,4248709354123799555275068380383,4129867110352403048884752454881,4129886453165805148516367045859,4129915476241102157048018441445,4129915477421837873158001595623,113023030504,104431195369,475123491568991181428036843,475123491785212348228244717,106579530990,489630601404366731524510960,766333278002964003490544700263919209765831008708859122,766333278002964003490544700263919209621715820633003251,766333278002964003490544700263919209369514241500255476,766333278002964003490544700263920095245575343786300661,766333278002964003490544700263919209009094327498282230,766333278002964003490544700263919209513629429576111351,766333278002964003490544700263919209549658226595075320,766333278002964003490544700267547610574182179692483833,766333278002964003490544700263919209009094327498151162,766333278002964003490544700263919209405543038519219451,766333278002964003490544700263919209009151504519927036,766333278002964003490544700263919209009096528938538237,6277802213400281116594542184562027375622655143151458522366,6277862082353977220460927005614855529416350347216272364801,6277802215593158053350140087174895388672923466515462100227,6277856096043270713082574043321780723521065807719557371140,766333278002964003490544700268756536393796808867190021,6277802213400281116594542184562026165958965765573901554950,30255578934535570724103,34682797512225863111944,93544713895070235278853838695759779536087821980939,93544713895070234791976971794132577941066893104398,93544713895070235278853837484915498537792853906705,37339633152164432024851,51428148119888562336933666786081072605171928544312062356362519,454574852247070182097589529,3723869934872273547237672064283,19797969280834683930549271726265629,272040779628483008852366622,6277679482703178689776604661430237709566472346975054730530,24795342688717003560231,295012731618624756815861035,3723878398533530386369204688172,6277736354847366016875440452631514295140434031159056667951,302264663006639271734514994,2060145022143449308805405611315,2476148492572930182314990343476,3819512132756706614,2416735833167861145145346495799,766333277378483244247019392924364159741746318195168568,142242811982918922467914589701793060153,3451258262443348090552244961912810118908347766260542608959030535132474,85080734133505068915752721102109676861,37192960029468036306239,421296175056100065825070868360578912102310360208447477235848713537,295011698492852656843920707,302267467019820483630142789,2179007819572222628763344966982,2416735833167915194939288753479,2047287610133179675142859125244639843718476,2416739461273719753907621893455,696978715322273227600782983254887592301905,421296577084850274418890403766868885185316796901848287554471073107,94230123860,2476164203885642158507327034709,2525624985795799388758018594136,766318296228415366075142690424829941252256458637448540,2476109802223759500195002422621,2476167837747515523384649094494,3733781919438559667073521161567,2416744296976998106865030305120,162184964348604980624268238839980660065,264782796933714012697236835,2060145019929785945975989376356,2179001772729533281170834888037,6277847115116021595895653429957665582399825588868047312231,411048357058066173695497577,166173297343346817027320409715485775210,287752387290192794472387947,2535573240645593299669373326701,277154422952952319775224271699651990897,2535534551182082530044854179186,51427755738157394261139755960968877018168982339598146415760758,10170294133399294109311005329875657360950990229,101209118102,309522645611320888086336919,309522645611320888891643288,85080734133502651064185549435918652849,27585226001110549700297291700278707,277153449070441320806481346283101099447,85080409565402373451361176314947868099,2535573237251068093545686406596,2535573237251068093545686013381,28272802101705035978496579027953125039762732927683530900525323258015651272,2535592580064181894622837904841,2179022327420179975438831588811,85080409565416876133923917786426349009,11419331910365539418917964654320821546968323538,1393961414839543386097941599321532872431059,25151386309447765522154606459917780,2228539928991595186434796557782,28485214011174031922648,1393961417435721528345035381695770283742683,3070237585569438710798272665053,102285612510,2535534551182082512452668134879,80426731772140226843980076709401564642,42388588039088110638547471222378470547784763151850,25151356591633120091309052928169451,24015403004543045831202720606361068,421293362203360867434150934523583560046626266640768215993072096749,13203092067130057774983161646336515643766773233,3723878398533656513547049145842,277153449228916991009379161167478527476,2416720116099134432634810799605,291384330143556117121471992,2535534551182082505855598106105,2535534551182082510253644617210,2416730997464582686614689027579,2535592584786602458074896569852,304682365432396758633715197,2228558062140731386156382819838,307092543226093552830649855]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 204673886324091493395343757832942723489556268359618395748949533009858714664190331757916594303204514628650712176752519187708305610797799208267238502430904226040053627207988564372671804872285744178410280502416858842033664658058596191272789893962856529530966380334676782178429557781282387973717065626823161334266326875842186198453385034134769752377070321137589683471484419864223865858820415275710111106502754641101736335721679583253889433541608655036045161757976745303844357041361713969683012142588789931974442991966604616983556173437616270494321220378772498128990000171356898901289555742150926292628319886830675480380860144291741954633406096262330461606083995260460271613441646254495221903856466032751987729899118102602326856853936436258972505645969299736822804456445702552690531098300326225597836389133558509681009810447237214406323219847311343744686034751753113285536172615791982466764908738756454167537058093682152094237783399364901613282057782882055086819473079852975602043019827093801425324302581147444002591013490275372608011615684825916041795153984666925762223666227711425072436501875733460859428052737445339444475495523860766461739200319891278464005005924590849600836541185480761550435561439028062015179871266591284718406725893114799618409094469931851322542510868894970806118771935978888443440274245817834155595027133155509707713339737050276686801611866780348285292328796756824022393280704669978981640647016868535269968446750006820685623045959584886830041499518197288228166548747767894571581590565675813990263087190829340127742056222259187647176423695158402964862232805589734375288500611303569646364531694343410506379687257526156071414386702437053019031424817365760097008457349787222802189535240563873012213738118402662953719787186895937730270757104562325912135544350491444354451588238930738333100155592181847574235442467662879301619137467818788889373380954354564751777351101333684423534211900542048722762089779030314102575025015704754710373061615268135943376484137079940598162952770839010242566408127349678776226933078577304539474072726395190477604029506354381663669806667809611892262907497361845267360662277812649038755540699034920712165775269796276161837337173081878352533086050327862097546195063589796793485752796389510599314840276070187917714465925343947641965473482788484593129263039224494114559040726710546843012882820341988194930298942978656775195908341447701501835492898420960146509073685853477458488346985088345369678895126696392441975300296252715305964986734193813300129296383917701716776663612940196488871334169131794509045423725227023565860816281524157181613981513058049913430511610287060804808994414641473857358436375187448698959722003028375659148795463368167459718549046285098745722766405857235539734330028345345872095071699815896889142947672097605143069311343819358525322429605132397121970547410312552064518476872512152018639759982568945464093979909170770713526529101620174913166530404859698040083714555137312245654571361935143182765618836698391214941881179054461150341571176609324133989077747627881562409564446700843046923097170632270719535597785029238534318710194053874364179244936687242509921039395109841998496285847762565784723166415440704742078842490047211411288219892795936916323876048875629828685869289210946389158440971189252073249813888853629042530767994708736961502556582518948528244192727330200103633100583063919916028452379207829294403423331870476682991331700713827527754938735513976106278733252105772865672601777977616413066129563514653647322753971221064536944566416783159210379391776066969617491979762186469559188147039063359654604235079315433672252418034636772423721651136241752000750296648488997453857568798089361718773497836065178731754136484472831998772781750782431510006995968153164097146361040331874947413443180243186366031620734376820947324893780060719240773508536223711672129832068714356406076443366129162383122730588246233222284995093186734588135369780943406938)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974723800044570495395517994497,4159633292952730481638818846210,244588337076039802588686110220977739267,299846662153940440689710596,6277772283674383966042019437247603519615549860862437496325,36601709328421623698951,309522349868841601067816458,82955900427,277153449228916991009307096971806905871,82955769360,275660470546840765208892945,275660472618516385813927442,766333278136768474681728439113133519401721177744741907,766334374842908404824515788818748769596064759803155988,37783490024808610928150,4209129124560900398920000542231,309522350535433726526887448,3060328028448395935792596391450,2337458098201018016701543388699,27599608148458812937758,317309547632615659758158690172641915485339541842368035,317311739751245410837715791247498266083292263993185832,357857391305911442713318954,4040787420632753455921579234860,6277802214130541286195194945388457910404711160974790759982,93546542648740630401247484487542237817123437418031,51427412378339949593329162104184273145427476353370204413498928,51428197159745503911546458145979018445765344014821254348805682,291384773153545293903959604,287759176754973586400646709,287759176754980183470413366,4107742508908418615,51427657673417325735453298297414736885376162892439015168284217,295011108088942715088803386,2535609509748491449034037270075,22068380863841420033864592078935612,696982703249649489134464017534816590239293,6277811195058816379226024496457898292931472170161922250303,295012731672674566862411328,29856974723800044570495395249559105,2337507670653596706381431477829,309522645467177112707241542,303472260534549017392715336,307094757591989314265683530,36455018197933184128589,3451261559077653250955205807379172824231813790135113921392748359194191,2931656008246552246138082301520,2179001774795568621825156585043,29518339723916216669780,2535592586705766480249178592854,914746799889189085788320324952080806712919,85080409585228759254296400410623383132,13955308070362652726132898336478819,3109856503562993133419739551332,308303683537808117436683877,10225193418219527299371861103900852836386578946086748231289,3783299521305176813237878625914,308303683537812519241291391,28042438110221288937089,10385792179644418643879110057629315,2535609511666448367955760551560,696978715159984189434856885181354175927947,227305653569578170133059212,2476166622032429292946103637647,51427755753132671011058304697649165071953559026986274277168785,168822178809387606603971444087015478931,9817686570217893435538939128551061,2535609511666448367960056043158,4248723863004630468084084709015,696981373615926269470915442552304879703708,2476152119645536931389383808669,3783299521305176784648696469150,25231862298595339648673559995782816,33101942368427631102561061720888993,3451261559479265054613591359744362504018199314115259480351090723395236,75439314597,285334978570979689565918887,51427829339860685622169966101488069240075210140051523277035182,6277865076971099660530369124368144334611471375861688964783,2357271185524969736273956116145,421300192769030600311836789972526980423992708257740444598042760886,2416720116099134423836301366967,276876482852898333780481720,2535592586705766442870347634361,2535573237251068091348810634939,309518217906306064357267133,421300192474764516606039013105424286427461100067677105503262348992,30992789678531565876414268742538945,2357324384901914691888170342083,2535573237251068091346663151300,272038565550731833475995333,94766929606,3050424501049752422387882268359,2535573237250959980765545141961,2535573237251068067156602033867,2693894148418124077380078540494,233349544545658172999472847,2535534550296422617535426107089,301058541308287839143499476,6277862078700446227156416199615427499308604392644074149589,34093618750726335108826,220049884916230249637975773,2535602259293131190786664994529,309522645232919560387008227,10304702164990592849198520632841961,454574999820996384031807211,167500902667128020416826783050263828206,2535573237251068093545686472431,2535573237251032038360120006384,51428123608940468795209726350085748150413536974048689047082739,102820189940,461828407020607583086941941,273244834714925284021343990,31289353326164872173303,309522645611314290210871032,6277772283674250145237274641303708059063932813968527464185,2080011867345974132072969990744461946951419,4050661917871631396599383660285,3050424501049698372587767830270,24989077562165678022353925388408575,29858074032689555152161891942962944,84415795567535305761764876140239886083,309521760167550372834744069,2416735832577565334785567102726,3070244848864273304883368335111,6277790243337075786542078163034004940245005272873734379272,421297380529373433925429958329201765564617125021375164729594877708,6277847119135507894145259332783017197619985109981083342606,94767126287,421295371660649700758915310324173178136434751980913520120874538768,309521759789204022328334098,222466703393909317098968852,51427633132527814283523708940406720722731622107274993724692250,6277862084547166471091155791142789742554335647382721926939,51428270734498338232903632215046978165551733437372970674034465,3723869934872201397276067010339,27599482034482358163236,2416716488878863553430177355558,4129890079943263992403891164967,374785156793719442013099817,2535607095586705468452793915179,6277847120962206420508436360342957825248895538390636042032,3070240004454149668973682399025,93547300874077380442434296701963255659835508004659,51426750325299422413816673858409319915651160199243042257246006,27599554059083795339064,24989166711981803550128392893142843,20771653705709708188323414859716413,696978714916545803743622939935099366971199,308304569143664240955299650,3525804365175551058874964514629,421296576079449385414702018447768485810276247319887834306496042824,10142413177601617588666006243120972,231611788816937753890343795236589465827231414679486541960817283486455201929040,28484673513235432609617,6277820180006622497213456148573921374214296755412240045906,4288337944261762636880856684371,36602447894566155884374,3451274724922064239971215674040042058407284370860250253356642487113559,696981374102832885625458337764288428250971,85080896402679367025142574303210149724,309522645683402684265076586,454574557099165003281635225,22716853402798152146275088674101147,3050435381382074904257051629468,3050435381382074908655903446941,81345353630,4462595629039074310625894534256548,10385851615279612319558610195355557,34348054069161224550889829110235803084904504694694,309522350535497504375314343,20771713137714582828477245588117417,51428221706615112457852241032083776174892452419579094452541356,766318296228415371392298121900860466830441764548384726,3070233959825051595825124317143,6277679482703178657105509347364791356097314359695361054681,44214974365898902536844484252674918008472383723483,2416735833167915194939288623068,2535609513438380717724418381789,421299188653489170298934625337388454869997886103124404867708622814,2476167837747515529981718927327,3050387024349290319090063022048,2476167837747515523384649160673,3070244839271966386558696986594,10304612959555172107361790160672739,3819512132757788644,2476169039441184532649277724646,2466271568626570575564973414375,302264220284781517201020904,6277859090295240887387545577120416189930999068634518001642,766318296228415370727765253646815808840617520797194219,51428246235520676349786707033389454882169223850082738439067629,2466271569364566459110237280239,309522350373304133230172144,5174388188365004046107196731675076593772894193,302267762492004611255801842,2179000564689157382078107883508,6277862084181568048861926884625445015481036330310112253941,4413800345921787898,17363565088512509717354553282828284,9024219777069450172568470313884608956991138115902434908159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 21348892576930661589314558493400980291794875290293106847616706658145614792812548990116878474108833845387224508214890329441173155324537028278106268706380124053367558004497877871903482152238551828628445826381436495445013636537779171430720504300250022759837992988952010738089706921085854828459982011716254033234928377913033535878244014082523419208078462598629706811181596604224096760098961189220966965907723006991637050409196665761870901373863786359730170398479079510651828987783042531934878333896764649531877649836603666114245507124487581419740828598207575962879453696090581427870779420325818120985855315258019025617276295045917730892549898013272491373271792253318659211853530541108655089944317372669800638199768006856924339067372562152615169121282191029714972410609759384052003476296017507890434031424662366837717632723700723162286694425176660758559845500632425339807530712188156306573788014341986215062648427276922419439171094232923708218204068534521800525017948818737237093551659869771678554760945570742016515298844363591166315161715956978490987147663476964882232823019237264142061033791905715668473403348994160257744006374824152499030558420299018631644215894127104268998416839506852333741869403665695451542560663249994526688177411009025498446280849767942752775504010517609035534349827417930218531733519809323242185184982348619699757003924693727639775477913864167718696541531176481095209179558135918832517504825978578854240219159155828305990091125926347270728352665891798637464900206796231049562566528393631188143578681512454868671176876460825482574172974157500709123234650588200850753613244096576805001889058778982214617544426678244201840298623746478959255305150250928429009852677852036804781030188991195154905747976881506188443444363307879204088433298049403081252491501534465530529142025424181592632139257220475788174470602408575522713682220502623424354229970173412346629163489652034098036901675298119738613020691268097676210435022014725885771128488277684649729603762566414160541809082917707769495869166029537796589433875918788172433322736298745365621024481635875449897326130478916254459303636947276903316894398140597253001646294440276415724395976323364154136359822668417345558510274466893286518855623336723204566921693340277778095850432498088312267714834373501913122730184969311347209269774688370461659063915277174848283542348729391813176536598726250631168983074079698018829036384550003827674477967106241290486581809885992854830617297777749780861303156940689275228044534889483875928532178304038784650128632917784111578932366690470949256205905913281949814382248431980792991185200347884275944506834815993086899364297550439638975840663985869158845800992717190449017368756266216467888394377996650648657862005598294892509758942829318103950086458278047554916279983700982409609552390754873790240947282846041278079090159054715663871843681861216429343672519600734125066786475883590141203221387347836448771434078305779045996372267224082362455503107298577401425359112004412703089247413726339102890928843091246677138857985701605446388469926891954805487325732191054152565248383844988074096778804895166363606750766804405072233378000650929639611780362398415749350849107501081789628549032572230643677603197031913301093714107182812095800846047732106356156031598353384436577969617537151769989359162553451639375141680021712410486783298950188442489361341886274730579706097245389292120420628291999707264875961297549558046439361824348579593758102715391125405700793747068526606501877768943632492777231385838480397735589421516529687926257401909721847025725942510217584544448403642415690366130241905354665298971790733228602847796838692690979039525624350842)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1272149491666300458289085926913464087531104615779211265,170161387176995477069626962895728023557,3070166259093691409269766526982,36159095574643086366731,10304702164990297935546492332054545,284125314881608709078587411,24014927624686742370886763183380501,357850307612056555664676891,272040779520321841877620765,309522350427347330101254175,51428246199602811619989925613083887255659219850501961243039779,2327604145616478826740408555557,264782501767774641478080551,2268154009510857614275298367529,6277859091757099336641624985294360756812872381086312044587,51428246235519579866746785679710831853973194275444212393973804,51428246187627267203700507101322893736381996787441249985894463,3070196483124643542324197759070,3723878398533818623342425708639,4129908220029492986305799395424,27585225986602111447124855753578600,34387757689040325974121,307094018911426702231246978,6277862073949227675984193570268380369738736657717441992843,19554471362787401401801764527085709,226094366260204621716723856,13630789516704225927292148277975186,2535602256193681843239114414228,58491062406781639478676247560183126167,51428270719526714478825851396267347338077622927984759500314776,10385851600772502340019491095222429,28272923437921690643135999800309147640028545112397028081515149873280063650,766333278315266993073775919511109704284480681729726628,4090301392622498481252409874597,19473341744925124201599600853817510,253907698650631610280138872415893887147,45677323562220431382320058271890768614548440291521,6277856101158258774904667221737227616060407769226513095007,22717170333583424771511195684870497,247857539806734889492552035,555392667169343382335576779598782557100389,3882326258719940343936451811687,1862054061462415769924861598057,37192960029470452226411,35422018535405181606253,25069612924076629232932020250253679,39881383658228796870685496806610442609,2782985929463230250751132703090,3060255481682175350000681490803,6277799224630012708612099629437756317503493972761509239156,307104349916928658944432501,2535592580064181925415606458743,3549205980934084984,6277823172430511090606125271552784842599813075703369701753,275660471844029208750070138,35126834603619243170171,766340220983305772386174997207081463940870894305810812,309522645467177113512548733,33208084958790971988352,6277679482703178657105509347275653628639668906756750580097,308303831273890294772242818,276876482798848542256011651,309513495017311066246388100,302264220284781502705277317,287752830210208947914611078,2535609509748077056287077996935,309522350535453506997754248,309522645611327484350405001,372367600176287969400625546,308311652801468337530280332,301055737187024657055357325,302264662988605082016061838,454574999820965605759785359,251485055405562098671163792,411053227052551430178740627,3525789856442185959491767671188,3367328694677325181649181907349,51428246187625805122243801036608438844347775575835109005597078,6277775275366986593659880885518700075697022107912175491479,6277679482703178711557999701216833612490208505581838670232,6277865077701449065781582012528126414704154447703514159513,2535602257226753569969767324058,6277787247623024199083861242862732582532963691719277549979,3783298311641415384663353432476,421299188408244985333878057344571026973032940650230410377252182429,3050424504739029172934121658782,3763488853161210071018967538079,10304335654941447557899518831368608,19797969280835568923860868998011297,10142403270453049909069244167625122,10385831803404904617226887637539235,29856964834787577992600490628913572,10385792168764086267347447485274533,33831970449157917228006705197619622,10385792185696870026159227760056743,33832128924828120053757393903425960,20608176124192823071773857920719273,10304702164991035931339861804751274,10142403264400598490692155161221548,85080409565416877166995646704291879341,85080409565427757499354152972433267118,85080734004719403193737504735049456047,253907698650631607918955630976775788976,421296577084871222486966035312325904388580835590051192153283369393,57163132643667681455728475384666266034,80427462463830570631743914838069909939,1611705574600837048521209724707844070873524,1241490983080968519200789682732888321464757,5709606065818255174862397303896967981438638521,1248192555934793988723529972610682611881254232887859642,9244375313765968602896380110397918853172734368122965006779,309522350373304132961737148,2476109802076023411418449385917,276871612173769171545463230,257528060955965180505430464,3451282953047305445130292215432273104297567142089085964481673951582657,2169128477774349893546155841986,305886274782577213576649156,2337514925536680037839022496199,3451291179766721048875208294660391153424133019260640644734098985064905,4090308651047897095822405212618,51428221706615112457863130732845001241068588926517152530700748,2535607095586795520659501717965,2505862675570295097027421444561,2535609513881102575485661977042,281713808976379604833343956,279289906552890390252820949,1743228743095197694121862142423,461847149182795861154798041,10142403264408420504685349713517022,6277787250912339585162775142169778051070236731735052523999,1677063050133865967326420423569042050521568,3070244840157428127491186432481,2535592584787124932802786138594,307104350925728376260303332,17526071947304213062846633768163813,249913362864872139486688504369450326502,766340221607590508382427295108232017852764654650399208,51428221703620860978365107166701218457216026694629258037697001,309521759915322405422930410,430393531643407235837729260,421296977813951468503468032363097420411979594974951556995416988141,256317954220373886277032431,3733781915305984529824146790896,1383059089332975804362779716082029803608568,7761519647993129378465917836889588716871916031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 63415780581726404194752589132903874156347405044938111944329299825618632543176683420536186366457361416924182826894214270352188955090143017375879027086127941191766165515967575719317041786818250792353618939742276117389532523324892766895107814344239128644590920565299899827550389533477382229393042177325883517305109216366802458790457943941263921192672705594740951686640253605120471206082109370236709532704550532649679295496816410166162905795260272924741637165739561454807440909442620335382757170849528124991096120158024354133932775355179347832122795739381529625789463809893474448736914128944261971457697608989327847847769533997436257160420124506289392070199280467278658735979482008792578422989966821742556995994822232089478089298066397081704648935994547477174654298882853492368649533388842037234123138254655932297458247530419481229090078946259121292798353678498802767784109464079365286710999740014906509811723113225842483360920358681861523698659757990876227030327910276047024991633113744508795803453279497952641725486361470764920823014260493086412363680125854490394297802125747496439412263790551205785331510761538032574358871508952035851069635692758372182628802869806943110367078155147191647887713566333280191208303894023371443028814690393961114725552403480516426193387721458827862794069110744205301744848643345875150579438050711451109290411947253128161234547860944432485825244783454447123347478643011615604218256187737944085576583935232902114970931490214174542988435310524426963604559476361399461155797423776572126678118373863159264092474498972325263483801151544051837727396365429220641168397198320806945488221098911494270308023542514588335102196699774276584155551579017746845538276382727795261991035581344339664539625508428434612612050661786314431221207756482506217197577951026029748208084888083047354108450638444561091949439057076977613029230814868428387579000152761246994164041973598245388184849552221745381859392403072222358054780691996355085967346049576224520845983928542118030035735415902644595053402113500727867600502470933993106279339703243031519506992593620572766202520185077508033205953388033103837118920403650065125715275486133370012942915104988888518993078984621724317194116705209461828849836090163552505149403646269069824742052775398843303064418867147458781021339011840579058980275280333175572397339138805340660683861213231991073876306992350345953972550459905806022866729365809779518663098953436800293761416125692944155583102211789682813004395377857823818848725011049211008494766473592606757391909589791885251154476544207572402487651819776901208917269394706874653437501200504331903496187553058023132470146660967227593687232986998339066787498859633145154333376667939346171144941492137378884618676374033834534226972145025381514080312998944932876213723663936689996369595526319338475123862393067379350687221974186055140613189609299610326602285962934425280732696615132574266414197737118329992646681438882284075051184434589272099255771081332070710820457408506632383601755269412813960446066613387776384685029377596011184506500117258998257522003615446200443113632170000052794262594755220139694940086740235373256392333392982568042963056205671135178177643772894141363951929975648708160945616346442083688194339283640866279507618412413875715044537678031300121482775206141903250143776681472563513579759855744167815382918627215597076666457270770677248655846042753959163344519856994816007164859914717068059221353842720)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51427755732171083554632377607600856519500319237569251596704265,309522350085058365258308107,421299188604377472512733853194196921771871685714162314888688835088,28272842546561550253826240601125562747156788954773036041822389709900749331,3080127808732633588212000037396,691528875508913310793031386910261880494615,31288920899224704031257,10385851611655196043942966307625498,3783299521305050719057461844508,37783489987422799665695,265992165457110434103040547,6277820174525411407183632296280658319090522947978719009316,15543241039315928964242809785616164960122835696033450419435470446772679483574986349102,3451268139488306865611925598087776571413355146577589874542192656521778,308308849382854663074552371,170161873974571342889170101392723286580,309522645611292308568742453,309522350535486500937538103,10385792183276066169276841876658746,3060341318957683344359503993403,2525681805457057358504417729086,2535609513880958484486842882623,18199259295180862886298241711057086235334220354,2337458098201018029895682529859,309522350283243135798516292,421299188408250972740710792721101177918871371082691185818897619525,631635859755516942799583328910709858900550,309522645737434879845341767,1197934844983480790348695737090046016690763,37488251812312496773715,1350361405808121316954179900885046580222578,307100217071619417765321413,6277802208284534742319424943484758729016696427567526583017,1383072378205488852199352480541425993947928,51426750322304440094275225310505934574798119889435546837457751,11419359132954649645644166842260893985628625757,696978715322273227605948756215245447371614,32322569069099636366175,2337458098201018029895682923360,28558900518836120726630953609337697,2258205755103839591112614517603,6277679482703178722445706214661368966649854832743653186404,34481364113432920647118142201961318,3451282950234256552485327057234125391550169711947504131021999237897063,307100808070002313457343337,275666375576688145007287147,275668146464145609403308909,33832128924828120053757395245603694,2535609513438380717723344640879,2535592584787088904016773520240,51428123608937181843925877006792019236235122360651816356944754,421296175129585017056527989499595574709080123028513574393902144371,227305653569578170133158772,10304335691209517672548142758534005,3793203037191682791815397776246,3080149578991026745310465465207,3050424501049698372592063323001,25151445730569651220407800007072634,3080149578991026780494838078333,2476113429001218344082526870398,274510732585297806310147881850239228799,30587141486457203185341765692726145,51426750322304439558991999017566028977058093239398702520834987,766318296228415363416199871493608733545753916196887471,421300393955117050413429612229111035794924098516004059264947985336,51428000856626911343832102934507850391170326768955421748468677,6277847120229849915519589630020685871227153670457151298524,6277865060527555925514682332452844411529334011921094286311,1165253116169937906556505916370921969884136,15543196575153440965452467171953284679168602982793341166870825772202809960722449406968,6277679482702777183779639907948432619934356088359695522815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 79140432738512289401353927932502964219542768506411097162410960409043197480017653560966158800043426521265074771385408338669201539023760561389494786616628034310715590818742433387844899411934727123355055857332214481165988282353555430118526804724392860662120300902435280536882177043266272459401483388419185342074805257579431168174722188766843511371590547937109662494485963224540273816306063338950144304121883900665306474448577449385049978110232904406320904929747532519290251350191403857230733890020900035472318773442590626511286150556800541207238117890782088342241704024159013578075129153733746558751248527799714477607630423694138189316136477713843134526971724194789184910872772522894729344022949118834730972056616213246255193620951772451190420450318756422205952004898911504758114138529577953591445658660585458423711800536906272564711248931132379226026212838936103489075658968635251974447111819695066471905305494369350929373867442397262713893198609889460303401758170026674527759920123865226278157244713164558245822027308421348062014598741917798589452227171861144659473000786290993143966908043114927134054376101004743669989941413618103070756015142246214158221561851974062295418805372751381197561378388210002971757175717977063726847003335193860286730141863648672690407572094575285271407780297125019358822005911916712987654942481508831027760954610177201372563991004035696902377469199385429169440283741366954856562214150667486863512069481071928003000592311969829521059462265804566055782293698323630500648699101237289472949749998157241757208465055244127021905236152443745487304614870832600790260387205043394191045786842742500909163393173518169517519599708436523532425827575722338261060575142085859127196734034607208864027502165920340828450562117423647726398761883671794297787581263976900812967522351903178275113483745642036512782499282497501883237607812366203717171873235224179228870787819584585342073106952770880177008723176383016583728062128108862327382516354464365878558108065415948351981174530230177331035980489853920382274776451096927953299256492271541606030657142665401336778365515918026581742237411429828130103922539424333078154945355747793157300685852863274599856484435222117468025566667032644555583245941514651130405837461505350339768794314357400375724482182309943018827823111613757210060227825957221673934392783140813420570095039841690169260583141439576931401308919840331191949802989843100290969776288332727782690032513541761439683602179996275943862887201112165385967491151843558696979505606192325531625574323439468867955354527134327647612248701276312037816169188215481884735925555863047411607841488169348287670912937755480385554878149795593508923607700331132991876889860657954332408415123694190611061817056171597220037338561669506784146490851189854883915328763285951632948743314824338422886937296663679351327687736585667666483377886325698168278787188800270882038172455251443349911691036542630922016279068449216875228337320345544706964437638955516676505240906316710409593084259624300826943536855318410047858476963281061145885939720855125303483098021933766868215614817513634879325890808957)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36159095574647381859378,3842681952546502449131768650907,28272977318312670284203810077947048706542953175956718045920590421661457701,146232605647891251157237260398805654831,2535602251470486610076297370933,309521760167611957567561016,305895130102515090966093114,2535607095438789163130358242620,309522350535468915193945405,309522645665370679878851902,3050387024349290323488914840895,309513494963272268764454209,20771713134087657849712969605029187,10385792160301605530045040577781060,2535609505025620501427033480518,2535592584786602453677386997063,99062619464,696982703574227486886433140666165929942345,51426750325299422413789449275213601643598561993860715795324239,24015403004544226639022612706073937,10385792179645451697589230561959251,24015492190628864643013307981307221,2228539928253725423486414691671,615302305899477270910535196570884424834393,6277859091757099336641624985294365594139644462074546232667,309521760167618542553570652,421299188653489170299335924412098793274951813899407469752840756575,51428123573018221478533825330746061414644667038998345964461408,2931641494053023031095441235297,2179039251644037018878027898210,3050406366572054293003138375012,2525699946428766116524559080806,265991427082939928335195497,6277811196886094801187613510559265565377308461345906498922,2060125675493142454044643728749,186764728412490822348797029350302686575,461828554846766162560097649,3367314186239072009213235207538,1862055270388235384555915582835,85080896392761338715454327031082392949,2614665985904472213940546444663,17039707665120274088873382851348301961787219320,18601070166536049604659561728075665039814696314,2337458099824367543776212196731,2693850619857224027070871641469,696982702600533162111968560114199327710594,2535607095586795531653274836355,20771713129249887563010896087620996,23285474029140240649479316111662472,3070244840157428127488770416009,3050406367162404153156858846602,309522350283243135798517131,275661946304400851691806092,285341177433676756256202125,45749042318667342388623,2773169452988929417928004312467,309522350517454507020754326,2931723701008756825879321255319,85080896402679366139698865363563617688,24989077507762983013914697401539993,2466271568626570575566047321498,295010370147117773816503708,473917517606792294112370077,25070177490018751505058565048180126,19797969284462789789188843414658464,3451222059133400078620390285507877234316106008604686212088634236083619,3525783811222792113366019251620,3451268139488306865611925598087779895132411441252621030014869122194853,2535609505025620477231066160550,30505942506474107692912768907484583,84414172380485669546492501320161435049,28042221911050895465899,229721881895328929153260972,1257893376614985299336512183731,421300192867143245482279821283205339406357562559452994357641485748,3451190793341484800959881325748482152131311826494371988801987184565685,3451190793341484800959881325748476834732382496497897471710217617153462,187506402908060441289996506490492086109112889591262660858726842171003025467052756329242039,9539018564645520669785767690770958557625560511814383574456,9833257708491771330590570319983817920880358423273635192249,10004897209068750882726705187024716629303291360519956864442,9710658065222500221921902557811857266048493449060705246651,9931337423107188217525504529721501788489591882655143959996,9539018564645520669785767690771022637483194667376141802941,9637098279260937556720701900508642425234793971195892342206,10029417137722605104460438739459057496383557030913136270783,9735177993876354443655636110246198133128759119453884652992,1897312203476220387866081241884725532161819624882291618379546268292134574020042177,377257187873423221346841812951918263490293381675561495545299825953288675859906,10004897209068750882726705187143567338359546445698507873731,3451190793341484800959881325770262882070283072069030903460537682763204,10029417137722605104460438739459115526151244292190367849925,3451190793341484800959881325661364548800622249851273698326065365261766,3451190793341484800959881325770270858411912507970559878547077744238025,28272154979053443489463347820531522218829077098726852349198127452494536138,3451190793341484800959881861069830702124119326401813673840474415373772,56377825827973983313358,421296174344929339007973378671500673262659822654496820235225013711,1802649865276115912289163091408,24015492194255641885658020816920017,3525799527258447132141183704530,2525699947904559668036477328851,28272154979053443489463347820531565790258164930376708199433562523728813525,24015492194255642137883793501068758,3060305056791571720208559119831,3090490883059083029273328131666192165456441930931961407544289182718783481752788446,3451190793341484800959881682620305659915888338511634526860723242606047,37487819466750417214945,3723877189608089100496201883106,2535534550886862549679277120995,5709649635920062369688077963029934654043495908,3451291176552526201284727638693923114431123882001366267683141852732902,85080896283817785163665322033730821607,2466273990020326920764349259240,372361697218184384223157737,28639673590623089599476208868400618,642511599809138600658772494793726065516011,31732093114755835895276,411052931922660649335397869,2416724952245188803124068261358,162184315222353895374032518914072780271,3070215825937757376390993780209,29856974723800339790458168908750322,299847252377682208361979379,85080734143412214383964900943617302005,28272154979053443489463347820710053433574367029865188161790570934684491254,37192671561571064389111,28272990814741049432732772850417198993856522980614096982398118235213274620,1043079802374431585057890050232915235426941518980410178697473703033547749615419320299213430271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 20530915365091782171969100015366335746601978828111694486678556897956782515817907326667480850569904473932248409800129667928713546488330251094790816097042269000584100470480110688601559963346092279721806598007385534620202267017446476395583052433617788811736823123553262873156804471945215148129456812194320020014951183554093661594460576362496456698533046890446404002951162217180888398188350942204872682049396616978504734722565928470323660518638990486001421909644428896764763482594043238919578211366215058997257468567938089719025453746008492558892826275606746739852291582526149073095160059109980065533416676371663539824191180865032428565310519087597188037950611803778224240961971897471276244496471677233471529600570599300432804399501570976518713787618510871074337317932450213705636215755918561184956647107131079127108950384299314481613910511623139809204780317381347603621502781858554500100884331619509825663192996650715960259748764854263830659777796487042624709893610503313036148721520388126407478597635331199371121719480534381520473585356178032518662864675208077789362631969454085804765251411720075379015661487404580373364155869590570475240210142980616593719498497753898078080835689513276629625078469342071472381160776939052726193098833308114369114947566194478518285211658525402985072097936659769612679304638387208525954064711942288113256382580878416353099429436020646053731472052036556686180688977633529729415264049987421396164571813036663032732759800561440743610066040122951930906693782042150001942512279316543952573650174816450667501786825078649580831084664465707721801431445983921013505703928314775519311900539453215448741062943730718118164454103483888665771466147492545599300084645131975171268007113027758125929476767085973142305912900779471789726636739179439952832443879988816742267683416912114720629014501159996662334284789599630570949979855445041345133491597176436061994108695167713121629528064295550887492131375334057301709585793073794093402571297231986722356130776599830689550885025388108052633341372274598365500483789138841103089751632843831544495153453635676287910042657210882443669982663123712174645129349039971486948858830217331865327285361500142181803272943310051612727241637742556913413442894483052032624659738553955595823325048482648231341084459759024682496091507042676968840508275877237310373727495450375173321199001084870360025249224402755279184725067917113819834689887103342099551291516602974189924602260308552740151596597365941076403584425680251780467227540693723839799014193342633004644539877235047427418350622816170462562069438756789072937342643207119211579367906779856989040897804231136729271861182532879564890137219692392498840529180969360425581595408641133517594982266931272374766962435823910845386126457655246595977896049814334547721785222086187074558620792393241623962593246681494488749194451914132812042296826006535208102166194969410536606308313234948274224774735326797424558231589442124610304737131385094956921532404343275775908898524151680926317103284473286784963038561990938898200800307273287032726762075371654726697647885525514741647385523163083997586424385741170581145427000464530395190881804127741207068125148957734876400750946476906930729892002534817315766932176468262506896572558573410274730615143542164955188590457941977909901901930666607773104987542838618989479261791236233211020415455950544477)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [75109576449606548619117637523169549887,31436620943808122166869,302264663042668083249225302,2179031998088632935745348804186,6277790243337075895436423667508522652351273713233758133851,631603954388920033909855359428586725711452,28272909954657348124810199631262619818067908311416165663054635797247827551,2535609513290428392381191331433,2535573241531253187980686827114,29856974723800044570495393638948459,275660767766421565703626352,10004897209068750882726705187143579428208380675920640745078,6277847115116021595895653429957665582399447222727673781880,29856945013239101721368796059967107,24795162348998169894533,26861486124537537535624,2416744297419774144187285806730,2337507670653596706383847399051,231605493588405809065683781267678847634005355996025580614177726458685212991116,2337464144601003534117673410189,6277679482703178657105509347364791357425479933002448772750,3763492480381408787072150281874,304674101705382885290843809,1911609144309572045047866597037,2228544761005146494850167873198,285334978318753916881772212,2535573237251068093547833958070,421299188408253965896554662804645332774522559832313705121877204664,252563705030938630862968033658167762617,83085918386070918423489461105858223806,3644649027684030510063299108547,29856974723800339718363189596430021,10385831793732464303987615941828294,3525793483219698919139366248136,85080409585223917500359771730263809737,421296577035843345474713901238130946988846484733371853828334689997,5709682307680071542865517786882694772717395668,231605493588405809065683781267678981460252624820710814116333981513896993890005,2466234086612545349162971635414,4107749086650343128,6277679482703178657107503595026467844601698330553947135705,275659882034475649077092059,421297581470200721959053001899372869953092848861842271893607292638,22716853391916786698027702912458463,3451269787403884332248591329437612361925042768406681255047285502779104,28272977318312670284200815095092283931371224659839849131776545632621567716,2535592584787088897419703754469,2337507665930563710560560652007,26861486056367816613609,374793864665728548914568939,85080896402656396549126187409244200686,307094019668183173308260079,206044457409234731477950880714941275888,37635303532075701673720,2476109802076023415819180613370,421299188530865581787238786230019019532696906312309856295957438204,5621570168039548715156939818738673083339532936745160645213204622024445,36749967916137334841086,305891439870876066513067775,6277847120231589580557358033055666410673232663844910145280,2535609513881066546688106077953,301054999191141112865398530,153551437575069246501986051,285334092911086967051558660,2535609513290716706329354673925,454574852247034997724978950,51428123584990842400932187668834540519521338915300510304444167,1257883702847082958498436783880,51428123537095606823950345013753185593245729084559589863989001,1267796893239991584389442707210,3070237586602492414321707228939,3723869934872273547237672099596,2931567749430542673512624135949,6277679482703178684333416505498561559892003123255376748302,3723877190198438989235613900559,2228549596708515042955090206480,15416433952269241792575318232866577,10385831787685473950608843332296466,10142413177598518121249085675249427,3451190793341484800959881325748482152131123648727625512626167300267796,85080896313541645765621162123046723349,84415795567515961472821514555293179670,85080896392761338567880387636350820119,377257187873423221346841812946436784856660043825386818248683178824611863404312,12489898257260267394153936120323303738756767513,6277847117308541726168604623561076246094878524882967469851,37635591797640520965916,871576285513700948363704835870,51427731200269808242767169529410919454065886462688836403470112,10385831803403871311273408169549602,10304583244158525925768669290602276,3451190793341484800959881325748476833353158825528180218394780402753318,337597330832048561228486412655002665918248,309519988901836724865343274,1911606724244071301171686973230,2535592580064181927614629715759,275661948358044484017233712,421296175007060208517362414004076065763469635209458439134509408049,2003698232897324475891654315840663553580852,3451282952243713850299580096741076412480612133001212461242755111591735,3451282952243713850293733599542688001703794555506674822272550608183096,84414172420100960024646239719670456121,37487819466751490957114,307094018965619447447625531,29856974723800339790458168640315196,2416735833167861145132461104957,3525783811222792113367361429310,37488251812315718524738,37488252021224001937221,25231872200905842596323598260543302,149555918778703749344625641970375335756,51427829324890888611345267420933649518998397482238617285173073,2179007819572727036320462282578,766333277378483244247019442452846949013233311809937235,3451291179967588421155256809061518673099730980004369519696114810756948,3451291179766794608661169857325592354081436234101454344211963797970773,93544713895070235765681198874524881174868050452316,85080896402679366139698871960633384797,36602375751213432479582,6277820169044021976517129078197230775663575972161785306975,51427755690266908698289157773064015254176094527978446175739745,696982703330828668123036808334367241248611,309522350427358332196888421,85080409535711157093089782210996248424,696973397598845121971405136895141707554669,10304672444757948457363901308772206,766338759124660495059493813816854317122146117487042417,265991427100954327108984690,36601619232219685625717,51428123617919936282338271960577007046825092907898642000912246,3451269786198582719338636187538391106076966658954482878647952234389370,1285060426521840917223159052494453521686400,295011107998866309462499201,766334374129192001667733353031172147786446921641893762,207960036136065215682191236,3451268142100071586105861880278139642516432474614927735958329766584197,51428123614922396424085473801482112938285933778573243836669830,220049884916252242286616458,299840464822645351274389390,207957674394377424649625487,166173459780896683451999504693614682002,309521760131525973862293396,147559724025512351499067132704340123542,270824768637654675441983386,253903155925727317498930467992174469023,15416493386689754300513593473179556,3783299521305176819833069084581,5149771113617462240767883811495939003745186831227057164782631705255848,308304569143664237196779433,51428270743479264813052908358611336693766878680966871496662954,270826244305052601908141995,421299188261125408660693999655146983219486801073774227508507844526,51428123576011376831787514507227207952047614663253695812476847,307103759801312864211083186,6277859095045790094952001121926086843516559259907768328119,3783299521305122776650426032060,93544713895070235765631670392325148770350440783805,309522645683363088960823231,304685907909820435555655617,6277679482703178657105509347275657255121637439949429546946,93546854799279725162112087009937328571015803314119,299840464822401258619281353,17850372625933577273983861078007756,276871612083697178998054863,309522350535479910310223835,3451190793341484800959881905627763628127473013394701481714741396512732,301058836564314606005329885,2179031998826989091852338896862,37488324078818039472095,265992165457110434098880480,51428246151696248111842876514585557079742766091242935791525867,20771653671852700662401632290611180,6277865078065843209655141938001988439899643452032774709229,2535609513880724202739897114607,2535609513881066520301169188849,3451289536270713683349634757638709518242505785993550438334296095072247,231612120114239081558504286428775550272064910411099672266565780837924116766719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 204572854497293900393173115621187913584828423475235804653176998091341349888222330296785740465034696577040557182530032996822201051149747864718923801714952673824144799299814465473550923136504581843221140163878314536611614302164302748610995265766167803478216613084241767030024386103723202220211279525012439269673619569878633230265750734028796597169596768831157706059935524041621993046193136764025981359237268793609981797027537413549011937270866078789406125212532717315939901488269069604285602001001215869273133403711956681019427452719406950155592540290068164538301186391396618298528881481005603077685233368745378141773480250988525874659219559091556947888764404429941284722271841605256674365833533330849788482772263259959130783492257102135254825025041727389746115958520733780033627501020546229061118254917631773400257010237916923248893894741619204177346416221902445649692882415215263797717996633800242467577157253758845342417543433872850810860672985812904462450719138718258682174366223124987006782427570704679578340708923303277513928856279169546347033236595841879309190655138375196880940019748883015434423687519611109772457723265368230306690776806371094137659417357523016393895291854923646329740024131316760578005486736193860362530456889730632266113640209925545166464147946882236303360534616461127133581638518411561469736247545821995349101051905757261458206255129220156467226040870724245680164557146124233168551281045177692110538327685296798605401172931156009533040530863292808978043957741488804667686181187043128518336613781290648324250308893757173402017307453210170392051689567661899576591705001328535740270632568536771029758093073774907768625702973800095507086808373214224717081122801785851907272574497521474671171313026988306363643234076517780956721997484552261079816380238323710828402033865066454774586521715458620548727996198518282494982269357396539129782877371762139340865082642451644516656453226100215269322200626106649257607263543850120931076366579415601446881537938638694785123006393970030304653415085107327557503218044536604518889340396435878578074615134596250758314899433978752116189502194838550742480109585917746203133225728879069812578305398584579212485759042441450334794727436548612556976938939768285091061918700292508942386213606819119164031478309449764641075704441664429337884460602272025821917480703490818295575153551481446392769719320596555920579667778336698510926152733448361364048396037768563154948685621404124517135590783989243995886268630379292530159695097405569995431754656468893573735190763599356482830330755913139467218046769486250063968496517884914075823421908727805251933174891756838633104775593579073700550948912777636910541595610018849641255391121346006953092265647405796079975766821898480889284091849670817198746273193931949300367713146484558757952460580779726248101167287807732942248620754545057481083399706425640115337751411224152803203486722649727961744297534174594408145803288681977003355896746819410026317868135788937193786186833979863502040374038635760669489661793153432750224591322704712637894513824609588219506404464749872604289385790219832186599075960957783622832239924799886577208618924267151166074660475551820973922276186402837818002581537820390597588735046203229504952876210080270194369506411421427358373473843808479480246488948458148592754140288311132868565278569545247809682433948980809326569489975432258275173445947523841721136574228823510997093919046933213319224869167492985764824996450449075779672275536091270741099153537481602031356813031082157240516948861918935362198525738588957002464591422929712858850952079771269308341580737937509779966210298530506094923231167760157699317753242533259570116559364)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277859087370631790284080221097859135855545882365281050626,302259497341767516307955715,51428221688650699707184667245744971465512683365506548984324103,166173297392874088971662289904080101385,32912919032622482006026,6277820174525411450745756788141813763830539831016311627787,10170103604520322934829386466227830582884573259,766339488269792835786291390639506022325064427298496612,1897336631241318677138716121643848645330623121988866525477815275511221597010010252,6277802215958667316154717837079809387214958189694055489677,276877220794718876200476819,3723878398533818643129607954581,168167626293144642125332160143993217174,2179001770811017834515887464599,1897355630921327616378280966873024289084927318224946190970811685881232299136524441,261159413982044247963115675,51426750322304440094275225310505934574797529755754774717145244,19797890041791246993900453969010845,1822467786679834455706182000802,3723877190198438969443599294628,295009337021345648611598501,2535607095438789152135241965734,37634745028551598252200,227305653569562776970371241,421299589971089606356229380209348185756895860224184000546692538538,766333278136817475342565054256709571973157152525525164,308303831273901293109584046,6277859089198936269761333755687566525889586773725394903218,766333278315266993073775919512318630104095310904434868,3080108465919231488579311444151,143573987109859426045422723119135858874,23204007592447390921342438517285052,207956493658623926976422168,6277865076971144262020101165948540671628608190124612002174,2535607095586705448666953326975,114321883860980586859363558275951436161,309518217960358054099689859,6277865072219836660331530265167442068110707311838758314426,421300393955060173519897241581296158854830851035997895995549950396,2060165573882382726713707864509,1393956100523738388681543802483130968056255,59462985421839665493879658722787771434424367923051541973213638,31584104822205691109831,421300393930570181535946324655419914975241603977925258806379815379,421300393464646625531349078374272177070315296620988987747046138333,28272990834493531946324067279209265731979004011026728347815462653316604392,28272990824623317675845317028721314381905935057399166013695163950819582463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2024907217209075730296143964730694908513060112786963220608660590641399605981159124229446930728515656761112676036783749168536907853409518722176778965384695030252856859715198251371541942916396615295010271121727625170253715795368894600900148750946895841498731361477117552161255051657206628833647787628042023988483047158760117187032048379871459295175823625380066542330894323955261681488781097581274198203730019518894945678957797854133633419784250681951356476534782121995055838362773813091109077614118652440360719146008734755401921230223282918602979835355130406703188301131159434616659972587399009195102658650090710279277396051103704579454536663518439645123780208022927665294114660539700570074353097484254476219996674131742626685693164779171764051566764043275990558459878099863406002179757704226684511696768715415072877781302161182762866497137129007832305650524705241788043537374089155678358760718716390346160490218700253059402381312073405342001593008157000146041788411273722460490506537489006149319488648954887464085348409529310172097320567128242298300546323098346565948189201939615508294213049884677677743844219769624439082104798383542112866299405782552925578650217173002108448947202545027629471453822431272020676900766395259374511174608933441024766195979017604605697410732627502423644926631461227682791442065234536993826731331654358198891623685428649977131814191675376531765848082318815683730782470911376346876691471303053802763541135639239682134134528115087627596889123516956488291260847418024517559719945567024083708030370772642970535681465664476939954645354939408015386758383643273054141501102449861972385206764038263851233025184973864176106647990489943680103251065818526232774414153866834425953523295616764445478595353794773628065494649948608781754277126381831498052336841306201719558558790602752793776851410854265531804063449469896062612980266346774550007574205505765047860989452181781088931154813645365031646037985735057856160858529788641757546983836787841531352919562031564972180766672344199557845667892364008172154815631969208274173414758522822140704993147980087236506314947608991795943553044401679821167987962935323412135016829024001842634623504510375086248513573844311710929377474970794755346149992638609055384266963764325100953125041387877942979623282309110938513407122166799885252614487069060431174712435302753522322759110414755833053533752089612451324310485249586014691118080387062736264768892075813598910083436722934902177650011982717753064770437430096391832489293188402257268375689378761323483542332499906980719257101597671506429889762988828926552097827409406543420317413026286940539622959806416725006147804507707005405335061760946033531593335842888536933299307087975131885739546453891607283874131429121745982334788338070756260075514756081106924758710885062046599076769250571781425986452964167866235034907046814231015374138654902840482118741618516336104040579075491901655333729979591724643747893838655148323321932638338906393238512533682294002592164932280218058718)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766340951198710529825626253072197518079834548138811973,51428123614922396022786399091143707984358137495508358704538182,6277802213399790467529743405156973450891415579604611899975,51427633138521432721225193793590772287196098793203365618000459,577748778222559801433045415740048640044868310484001361,51426750313324973677685895731208274215724440137258139252826728,469074434423568045751542598,10304335654941447539871924840080260,766338758946254533471248947544948443655305064239997885,62275126990301740135565873789106967398771163554668780161737667,6277859087372059070647881657363066563720149352072619631558,51428221631767594257621142781033162299757712920080213588976586,6277679482703178722448364670662844736857110925869808231374,421299991901787041289680935542068732836185486674756515582434485200,2794063138145328586616092013439409403991856011020202569787059443421026442799948763,287759176754980183470482396,421297581445680793305198780165639317518687901923942445938669659101,523364565128926349640504762778694879243599653767011992451449303908200011491051938929417851362591547559737033610798079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 48261694666997493075119345355159616882498980233812522195341871016729394146014940330509050142913636582010826275658786458363619037043131901159254917690640613800569819835336086902073677698879908836139120091476216440877145718902290493920221576879321188716172271757087888449421527683506614917997509028698398778193118712533834281678568607998240955009847493148760693178157991156944139391649248923487330603913047537883903092062385698937328721324536789973455708881762276312838817956928625561907018282620321146845220652313433278356764313248907281046149222425413136990728735930512889007193142940706788013716698162044729508495220228194361263131562079753080969518667554753240447616463375166438460521522280988323223809417529662675353219466609689936403727279570954502795826193114681833036235148030817365715889303176029034547145721850858288392287545520843433346186658832839066826653951405435025735431869706964561495872819431611260749096306577553182386010829207705745976555709431710434624350702917806137598666022104457035312010585353237858957396120868252634084006195445180376772814264482843310227461119189283173463581584404128370106669049836229792044597411116777116992852433700426013254229269929886734459706006746218726274253128994390263425526688845451560968225808814376720236594865841283668540379190030914967180154465884955450410190880715891915072437546892590111074828542074414285452395372858185099910263967260474503294437391051263647073427858466599981699271305354841161660755550596360174064700541784250079075958070848702219306694167421502023887133291461472583558705934242249049226683082585806716113265317209939592877177020704261906349525021725111345910549210937628316380339072154733280851819182512683379945499139674486840257836133961374651294069608346359915038177487063870429462491973148187717802965331319115963771664611291371078704727119762014177709171336897168752582692602493610092394713598601240504951842934853987384412998597198667766123950201492705968375976073187372696560206595497342749989763155676868554722265808894409180649410528336818608534659558521718085404392807680366450260697669452672345589970058315745234274082935342887991752738390678798003499156560563331837437611058535289762942174101341315619310065794105494575004150052556583660607564030820504988341934665993126997912909770986458630840625830196794104366718099814955092866099303751769249989048125361155127918627547171735582964911261713219628501393208713447455590610613953024468997716876165518976058717717204067120257789951285643630713334992968644341693097018790350717376602610672564676856100675507476636324924807531152647880120529667637719705181635787508324602368350766554933179025585060546976473811078425937892678243730324676008345390712375200982402019239276613651117236896292013775715836388546639199849740787451843079747410667772701695973027999944050169)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277823168044891108683059529115918426843265111627341899021,20771415983739708918453412061127950,6277808202268124840237177123383231412105143834878101825000,766329988509150184917323106313054955273438037399709161,2179031998089119331102979892714,1556449671666068072198216314309154820039689190950673564628157781798412241200669919311151113727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 36177095291878688754464779109828560067745081670218100290257988093335973305382182363588729479994176147268772776116650549538752554198931721063987811905733250709123010052075413944999034481836220444229255085441266753997796224065755717042201442515166540577581922066842220611502437424365935858911068278004842359077503762484822239179301491278863956456567400149648796008912027958523581508878256345283831143812388646397890762897815629066566485107236577611901664030127738977827846801532689266476671616080265351517238251345145105688050638900147719204208842587900554466078039862337002525411738269359284371155848584764132777346829585351940299238675764376632219728826389997115847550456022609836920114784380653825426783254590371416586338737405538123058754224351237216557344674624866783785030181961264251114634655842065880026838158012468530197998939213602682229142966564007273686649537092961354872045285505913069532937534965040065463543502566122174907772443364351344290026781156288664816362704124910771080564902254016313934824651516726896733116607162638253274191100388284039462318782978137965012796849065191863880477626823760578338588458788343578651958775541478776211452654730806985926620048354297949406829855415963326574562435828935187594182510580915725964269689409113634442123214657461545394960211486294231446399805959476628299320685724788365282412689546131493668156499880054298001161196912024211888130328933690513210469458795339061877628095308962734494092232034007113940721922151806561543970255573642167204208790173181351710956192805548617046636112462174308775750637219829859328621692219489971149682638396760088992926481378372792785272856000947573531927733453102456499193876125901693467493136342393038364831801489376580161100534932863679151924678173750225213995753695654484600816746823694382462394792672993127486362143463983040262324786115097116354262394125621418368947324878502199127710666863973309734189106466784467245620856213504381425190440987878669471076889853856307106780613074606158949990031842625935015047442932157700155693266114335406852905132045157000192040417610098067821315087767353664281361194325883048008019955824673647960615575408853346400105384493642176193546276417193479570570582493557970881999994632295570144719535766660491083787117190581937719489488717181316094057950528320021519818092532433134881248914935665858081784795623111904706913373020586366538947604439608037013204578239210813204876191939077351476152999777898135455796997111623660167284754619848097475594637726118993435934915134640437469079025659958431722579065956713823761913245990284192736414216003552912016698727997038973559428481415989960292176819391577206708000191497398878936478493912927563609225814108699012602228802106326260687379817578881465453361654383323785443047638290611687541633681164594200633531248489926253)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20771099039654923949727080700716693,24989077542822274558659704872150738,93546141175433372182290418251105341219901030147883,51428221643749350769525735079058514156972522039259945118345004,6277865080991121192997628516967131351407670339723192575789,2535609505025620501427032958911,22717259503954093588206726867986368,421294969141396144765801994537186505792038629234245390106369599425,37783489974222216669125,3451235227187350896454001707104632524630994712197836175831950746331079,421300393047712053059750626345949955045947256787477405315909429198,113749788295537930387786512880684776185112727413890231455150868920380258971787478065928969648297748469,42186924962760478198843082230692809723285987452214691299874668036540999679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 396578670641390415066738392771440796897112397216441143312259204185922243802392546477198726516334993265105210216047260838916609832466346172731168458974973179661441909499566376436755337012172487546557522322379720910666971512004686761475529757035865785064169407638172871362339731136749672301967794438676745048834157914236611174051275765337488349988244036171575999743913632595026049082963424275434185161344336317266397442899731181381147390135277565478761537498976805487766899567543302275995838510005468661396531852640666623913647544608264239906810044632525057105420637260708934600438591404605069528756052311511823749045299003564632686336700409517219476404915613097401936683715531151153939789095167690865413064928346545233964669165618607481098634123647992072953053623222737603017408008741680489368596623688292167020916917054347860249732688493504059373781019739832033760089514948042543920402427040876497035453563661200690394928266591084034696062525108909152868056459807795990679704228256255214727944215773739699152316141028537508303855959910451139175411067827159269611754521067381255881634269861804889965870857665357879647096293857401008821323986988106165430508103716346459514467860674759097016246483071761639187530791467336730721021648265834987281223356378832508132940941401586388075036122005743730863445632598866161945572482460085042688391823882940198216497720677030114188028169245011923594519151568223317154813993504532393324620822505571722356100637796453731050886717354033615723684078362992266691521854507322227604028080032203406079398145145674947149546794994868664418579587207824433382913865320232096535839531750322105597553015169856726928069397724723665195829164584004863955218484615102325367029770139382030289087048794506096422372233994465345535757388010094779661084987210079783140878557174763901634836544594483672039615428093899944613899243608664772399793075616749775887308659485514311227357831134725861844282661677098172569557053880078122201059665872154040199119459162409050696072018366537173047424095418535813446202805114848105144632738912471190732675120461967974373830817037169517987690815310129882368824192606029396196758435835818657811849147745951786861391917390169860992515155702947922935212146092599587783473509282751784162142584707743577935901008778654433115442234489392361876019785551046610599666123554348561188177427411847173465195245992888830869443509794588334178230308108481728854102641142625888710259057444494318580542780964394898088488258394098416458632688099789182770604700850578549331172377797814941491472705273912793904462069682761050065062138479576067463999992696146955691107888643020793618776707621476778235592379403663837684000541070351620719816070833620983402203622555582741159562651748350121130670064870412618015190983268489734700982493447623969887356024)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309522645665328900048005157,3451235223169883183168274070804019790945335792319224836101216927098936,51428000925478619121541890932136815604736850370037447268903312,93546274979904563366029267465414977110070066031033,1257898209957062497617536919994,7672371112377714245967119790801800352744483261,766340951912334376178606193596503471360550292543646144,5709671415985387184576405404726721095081830857,6277865082452890635277545157664512501849054850209117776337,120973703419723295991807366943229323734,421299990822784454110413063168725153490638569784765803154204142079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 29799000711062524285954157633235897836889194146560557818913171420666639140638096837917650555205890065984625864226007936522561388102992131999025724828248239861677729997156269713128122651787810662108345523418932802569603103012963235028751131064923296856680281858813679927687377679139196789163222108524611596157721407444681491762910020841307286072392437511405497383165829258755279289900992292908651272705076644985440157307581330340155524444799324062660620821508961027502612407142982578747691619059171273091636902305021152722435415617952286937936043627322912038049974993447187160424968934847107674033465135963733930112111488227190100064562901933526531631654549159972848867187199639508233910964031155954283976118960560252751847482508853018339570932642931869093625086015352408395080536055525024233830923520508317273572285246517323367333234100035317151515220229622692720925069331448178471919303672294837688797237543349457160583146080443303871617311275839888254043171381804901933181863726993971878824136554417232519488706380307534515587083655139856663137865058603538260557475399432838438907833142656363694180493573604624167714206674896354388834250695945201971217335306710877963688584556238886533958181909874458183975076330590413703994577894581603788103880824488892298562854797983642466768578174697579888690547253062734975190168632475795575208536143244036262053136216026074584967864108570177371746880313895203324678914020107419181329922230840116561744786474391791916474738000223190333716012663069307913036776182049378272335659672190690725039555142793532641472006381137536492114369415268340464617038861061689975948784811892168806477283418431705834134448878282734277855223610243171366464281584295346869835873009180726109134462069017407403030997335736629600535989805814501762201033807062744800393357739160311259355176936956171013868475810767559419556702235961271288352498249907277314393165330030485931093535150046604049151917501431496440640037300980653440857371998487746797370233078565724676999415972888046788624390876421891331444223247366762128973474312116854070341789689952157634654037314210078536843258133440945916795402674538104792637421011876337523359313953762039230961228417583460161061912086526362702712806788237849626409042025025544495278672761583472680326739381491559607608689129433411351676758715602326203073139837474556764080878987485625166009242210782633760224036899725702493315325138739164103634499441355169781819776822552839316585328525426186576034379643639978481800471776213238751293937367680857134348934520621574146919099867237023138218682360490058047803608418515266344266089928422191104176623187267598806970356955960633820634072759751704834027710642441571217462785543096173450151772531017884595753950813995648653041518711134255329744494783779140711951674956711091126110845747384338561146028)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2060145019929785963570591345343,766318296228415371392379251540484294227455782948318189,5500454463257262898712529525022467158632441449178214964681693229100015,6277859087371880664686293412377934277973968165180571790321,231611678321568363388273866486970288113169616501071939221633728399960007748607]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5079025651027032810405111893596065301924698364779645072674238464332888909527733873282152879774401572790101482032592543798856133751412605751536040940508766301330367411548940805187002702731592680009797423104505990130305776483905880838255170628685535926674176119132924736439599863827695584753963040176646254791402371682974069594239582027999822003364724462770655265511907264314305453605374230792791122499744082660425932053460647725527473653420218058447494803125733103021479983381646073925071454241138375637042008748760242187838668903590240917904046032229087803488119374109645569705389023615421021100924078491583844985623791331479070129575118202306608976121352952533654573145070830185725858497869896025501057825593757172853328536301109865794073001451524152619585757502182563641384755324260400810879082747188267804065654844845846604239629624924167575436199896190974653260761311352012044563392908461200591982422117328898305180003567105959864404642832507112462119958379174859895797456169055341139275733478008346917580850080227523369919561608152555807731219557218244527968640690858058667531080307177279286678540885336908991442835726678652742551740818146387326325423478411926008105037723252591356079218001723581768058708382278197814467043411479967328494906916350107982016136825535763952023253984875678191270959389161659423016321812072041172979380048507970957105941051012231396390528926680034894641097079632736258322560201087007609072289734723016051390132723895123318317497778569822161505109940704589114467295771900414805862339569355101718309418861805351859604087682725831303046686195904102978361234504833091375373734984927455096841370363965886654528837786288686412416293676441840628521019982505536057402889241630106025408576405512090567440326049107025478621254897127673961958086314251002634769310963527814607664255871027341186787618064742754048312161035038350990310808517659323893306843770761591152965546747145910401186598090687149173878266749192656045780629869864054646001358551205035410587600476505056067629738003877068330535676101026596596167228696240017536732680330148017320869388277701697944404423990612595962644277268593152451760073396635185394818060121391294726298583207680751989357134303545610092483794512720095290459551193074748334169095638636953261921536768460215146353381111024904972844406230470534054356108662254849022815965283575139616732835166738724482977222451078542215328902045599580532140285486042835450921951307324060629466578893449770766231263573420583008019403792296145674182252499537392990177937890864737226409132919812236989567887861943049243242752120247190444866974175554417928731472256420357940792643259541200308841451659961935246637730965002813712189781935715428531162860677794699758100496539113669568661497554810569484056743048708927966822156261137853)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696962762638974779201728949446153438276622,3070159005391055660314035694611,33832327020622881016240913838124240,11419032457894315889364171796132160334718184657,3723869934872201469844639755474,22717259500327316129411219466267860,18422353867429172723648597384252500375158009045,85080409565408413800796561580231371992,2535609509748077056289225485529,37488323869908682714332,3451289536471703619350703576157564981422030113200111156361862348942558,30845982844480278113503,11419370058544647837028720728815864688082332915,11419359132954649645652629322998196389851573492,11419359132954649645652629322998196389851573497,375994377635131856924749050,265991427100954293017685243,93544713895070235765631667969160847239065230355711,2535602251470738844640778956032,11419032457894315889359334764688128510931643747,6277679483068777161015800461045004269256793667627015089527,11419032457894315889359334764688128510931643774,931005871208554281049939750276,93544713895070235765631667967979967387971667340734,6277850094750923488767233330125848299218420269665198943680,11419032457894315889359334764688128510931643841,11419032459223949553157872737567447771807886786,2119690006893424046844519670261680543500099049356028295476530911935143351628836300,2535602256193645814427327049166,93544713911407112610204308881567102458254520102351,34346541114445674771165829758635445694569419098108117193795474746861923838,28042438110221284781567]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 180382635648959194218499430661016478315089266450278298469625236875102782455935941484467212252218052138552257373320530989075095898790809411626570032968518022259233506531666793735222136391661955717369381388889172911445636749539068425195774356971962517520689964842091238408557370362632757629111868867180986196322048872754973434340845852778079976202898467509675970403189815194945815737730681157990482123648469733287251360008253272262281319776510817955373047863492800874481437084338932947254276869911504261498121036046739804664801509177759301192302779938243071206291770876674164683127240010272217353176611677670302830792066155300222141000639612611767331483853958007825277123802475313629604545761921253834140854425428313766893422595811650860816933869650653564835954443420271094449125210372227902563206185290565801630115843918246111079788369076338202614645469836823863178847958868576963835224317256486330716039364179506092078979720483829570673938012146546571720989027264858960078263210695321005103898088874359345314465333041275582354463395449804467537550857556043004663770804944498195416137185492971154614269662061142985630069693847526246761649841177554883495332231186475739701491870384353921545854985314005220539844327723462272111736032118647199127753625035232724399415162015092570433177726600323438411868581379799635774213027487118923137890297371061318690533493263189046078868247918311108365585625350589348076663392188964114959821865998622558256332043414477259420266795690886053214808669644440194643203137393294729035206229975455770967334074834922127174055740569064739981123010885711047844893811631132387435038076936500060952997588942105367207376296087837858794854674603003383777177883961215886380956758924276382434250570685777252833521862844521140339289525739111878616577309792472825790643282918921879059115682274880691678366781316514822734374152647983401791373056138460655020165054915563295622770452673006243129314254376268158116291926482838774701492688917963151385984142558985229873716218605998467693121014551387052171598807070043802972845097954762282404046996913538026327582898449513044189251532135408017165434108252305975665739652249366284820760757612455348902038147354303324120240801019189509319640163194161981076582291198803699749120351383769714890246232821706008454261028555135712455749071092045890031753848423873331061611069125899676226722416583236272745798139238234066016520962292075750785523798131307624988315347634024453658175927866684435023258745924984000341056972846691988118187469946223679549761507339088166971618107386332974954156025196654331757792778642273903815840355681288033251004132813404273470575013527779044504452436132538837217882206918098892097723091808338105939304218946444347568369681044925046055152854499524955894608226843985599829762166915911252621567462698062707824104800213051490185108641474479310301644336558091393957844990305454960230635143679765965720068565346444681032142570299422114911116098338254976184275488594369708)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3050435389646270299072333754074,11419032457894315889359334468747457853349146368,3723878398533530386368936193793,3451190793542474698048105637731347306114322295076342481447961482374916,766318296228415363416199871493608733545811093218537267,2990958649203804257904779112245,6253159555507882074852096080554820373882433620536919568241,11419359132954649645652629322998196389851574133,479174069358306724394671279733439860453239,1257849846726135837503725023097,309522350517454505678581628,766334374619813840553277797171253696154961445637205885,51427804697197680510058237718548728656669880602138677337272190,51427804697197680510058237719035526299034885860769228849033087,51427804697197680510058237719035526299033852536856326452948864,51427804822912032268388561075858920692322925759120059267428225,6277805197420624688877427215931360920823802819926583291778,51426750325299422413827564888155072619708877196055399592505219,51427804697197680510058237719035506487157520692313411368136580,766331450010787515820241270380179637325856124528111493,766335836478393763061583611490627840649608684658634630,93546854799279725162230953438719164040615095054215,766335834515699508528995970578451496664265227477856136,93544713895070235765720812955486649265703355821961,93546587190337342794753247756544974572501975052170,766318296228415371392784929455207529041495587489722251,93544713895070235765720821419590916219376133091212,766334373014062177626077707464033971223832203135168397,766334373014062177626077707464032790343981109572153230,766335836478263094632685971120657904800354885665435535,766335836478426430168808021583120324611922134406934416,766334374887553451364542915239652251275995582702170001,6277865060527600554232321613365977635187555777054607028114,11419359132954649645652629322998196389851574163,11419032459223949553157872737567447771807887252,11419032459223949553157872737567447771807887253,93545249145625430957364751985047555118061499854742,93544713895070235765631667972112686710772760719255,93544713895070235765701009543259071676461048278936,93544713895070235765661391834486610900828370120601,11419359132954649645652629322998196389851574170,93544713895070235765631667972703126636319542226843,11419359132954649645652629322998196389851574172,766331450010787515820241270380180523201917226814156701,11419032459223949553157872737567447771807887262,3451190793341484836881766656820890054676114864069116482840466443874207,11419032459223949553157872737567447771807887264,187506402908060441290158284278276537854709280861955850973614481150436964380014707819392929,3451274723917556313817245164317373841557434691919046295520580235308962,28272802101705035978496579027953125039763057475947750270101233011615215523,6277802214130541286195195513295926812651483031497826774948,6277760304474964594555838833980585048698682132890207530917,51427412378339949593329163433817917122416382665656209719570342,81960117936691207231362510420879049058668016159922176572927911,9539018564645520669793743951607518044242458494849872179112,10029417137722605104468415000295616983000455013948624875433,9735177993876354443663612371082757619745657102489373257642,6277823172430511090606125271622109484799794371097720663979,51428148107899497023203192492677817723971723451097102819930028,6277814192599834325215697963729265360875342932110615130029,766318296228426261757997833703799621609211609447018414,766334007638652844900348196156906901711293496247594927,421296577084871222486966035316978202373828041145214516864264581040,766334738389471510351807297999322226564919218836746161,766335835942979873659660201861441888976456719604789170,3451190793341484836881766656820892713456624992394992295696259723964339,10029417137722605104468415000295616990084166889835011321780,6277775275366986593659881453426168977943793978435211505589,766329988509166521794167639336255637804993784086671286,766329988509150186246713440612635586468126468792004535,766334740262962784090272466160860430346750496685305784,766329989044400740112514799769686088297186078680821689,6277679482703178722450358512676326733000455461049122303930,6277787247623024199083861648530731696194938255062689263547,51427780285024446294644692283419537725015409143338883356176316,766340949771430166689209693372841688839803076561219517,3451190793341484836881766656820892714430299507706991994057476342689726,6277805197420535480448791990435221112130965845971454799807,51427633093616794691225749646557434218005393551307793147244480,51428246187627267203700507101322963061024196768736644336857025,51428246199602811619989925613083956580301419831797355594002370,421287938640317973252525653194320694252564764588334079142857682883,51427412378339218842510497981547439664064223208106046076104644,766335834515715845406002733164292048145006900911943621,766338757518974170334832368036132510824423855448534982,93547033205241313407216083306613705998248793485255,6277865075875196439983512222280912959615035956162234560456,51427535013902179274338814712347676781504573757291218349731785,766334007638652844900348196156905868477452586398920650,6277679482703178722445041600643669467789959155613416435659,6277811196886094801187613510628590207577289756740257460172,6277805210575165286357275242104100044498918445658293022670,3451268139488306865611925598109559960457345180288086360601092708249551,6277679482703178722443711885840330203378600235932793057232,766334007638652844900348126827427965217698675349139409,6277823156352744211012486265089671626203117057260417069010,51428147976199565219981175440391038412179935518481987979849683,6277679483068777150125434680213474898142887680397907734484,51427804804953100148866426016972051371425554080457377258549205,51427829324890888611345267420933649527460878219541021508120534,766333277378483244247019511777489148994528706160898007,766340949771430166689209693378886317937876222434750424,766334007638652844900348146639304297062241590433951706,766340952179943318560973671294931794691717150054690780,766338026768155504883373186952250878889634525877776349,93547167009712504590954924056818498399225957986270,4071373234678411461863864193594950985017716972380450973515842388897764,1043086762410467043452159943337059059525241979816197577027189590917366333823510576608184676341,8544983082799468702504197613524129688006553854712629816120114876521060498601355479182269174034431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 244070471112310729736427476369612581963512365591739739609792683610750322211891758974646127928006225553169675145973826522382156163876877165306608350361696564952202047710926496156835023855817970982867891369623183153616711306277503449825087461419660884759680492896215993580279305061542817593430673356158255840815891006555648349252408716178048414519822787871498768670958435543389022174032895427151175126367956918096670865381000380456466155916528847235983291660861450134538263724071447465701503053913611163571205505818669308159008596080808901442675098253814232667077192029891127715052464163191399361188170493115411127863643187243719926278849720743368387500053800742019702138610227585685227939573568209001494773831666694023615224610557564981076741492006993211222191762180951687471783110513765214220018880617389882134441232765059902255492423402160689945444454630271581460620407741577090429680441968072346589073031720537045842283768734879251815458918597311203328217361688085616146226211697631159596059984444300262470261368022458978820980102355575986897628076204649999327025336293443748190359319450586680782555380917108183051818885211262154533536805394868295680190331995262228081787052844993221034453831333825645196000993443545916804851930102057144627128907620704705056116658377207641643748664130182323511034434363576524344173935667014996447264174451505608814938019293920097768315091213836245567637070797919009774226159588335927499963604815285698760649073403473863819910532651187581190619977396276503395709328952409969255369878117918229237725406662395239983144108372495181291549008460942043717134989184911747887716398035293968281599512805565084153819197133221365658579482576043546602868247859678332303219743381241603348682118474557209513001541964493181228499269420788554453162942237685231614367248910397599581118733968139935634789668573299909062799427856295455293919075657246289221973255915073990788535729799543112714666024246177325678717104329213780636391237971037859613051932443365154222599677324045498113174482930270369523130843459983990610545380544242466045387810300636179528159678548480726576355512354255422705063153857953139414119936534754734810221180208578089575902988986936385063560187588389178092574334141894394705946961335933614296253019574032653232949128876302397889222939830681567701778380991999898649710395931456591026691487543388237634851603336863699503540722439929971114285018525538751980004446842902333141163626968584319687667956145548002256714323240169236837908205762569427419489217050049171145167502923553352647737706718765161879443228335995145781059459155795696707506284994173501149729383860797924464590642826581194937054195587815239884286336551400933608675576914076056499739180136298116289578752553599244742991259336962817671296937625861268769311337659310609216708844936250046330788055215678658062972826850466597313351889900935639902120688793282618118202587052012989795139133339792187691768767818293222082838983528244049705565443762650654800898584245389275962636927134421230014965311638702929843329771553490736700098221864212580269769891298415259888294765878438850717312011453350987324821497630777506064233688207195508608697035527574362890230244350874944453780412229767177338445330083930276407930890030379580865476672228208)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309521760167550375250669818,6277679483068777161015800460975669955207317424648123461883,421287938640317973252168781350206305502448171383827132099223236866,3451190793341484836881766656820892713456605163593698976535344470110467,3451190793341484836881766656820890053540072122326475510726996703457540,22888965198737846837177524936313053937342441511469220089394085389828143389277575688453,10004897209068750882734681447861212043294435553197509980422,10004897209068750882734681447861212043884803429946346582279,231605493588405811476360662652327961498628694084057781267989278042127946297610,686226827153265224018716408010858541605842836137232269643737346316,10004897209068750882734681447861226552027998777982183682317,421287938640317973252168781350206630060620746770964542568714613006,3451190793341484836881766656820879419716105842999492406388894870941967,421287938640317973252168781355524110070087277038931772353217736977,421287938640317973252168781350206630179479920374352633551381737746,421287938640317973252168781358183215207706775872765260866345808149,46051902816579983074601572879769134711468148251999570994219375338948538647,3451190793341484836881766656820890054675867242209565389981017306345752,3451190793341484836881766656820890052160848451356758257411559489057049,5500454463257262898712530060300260893994898947441689900869744256758042,23071712962647830305986838524523738723062908544451255931782427381812701234679901729060,85080896402656396549126194006313972005,646585137333703064076210799346476369984035694574547277,3451190793341484836881766656820892713943551392616883475141610789810510,10385851581423638838244436716859731,170161873994436414613859260551993438554,766325238628828859482838904709964316265318352231477595,85080896432399606900838214405924565343,2535573237251014023956775547232,37783417921032668590438,15542781570877197579176726924884941471215231517930196709367704259666193235430383071601,4543804501660824444815410620576116,766340587072338934849047713980968419586869744299815297,766340584396020833962506378763532399535192760294715779,3451190793341484836881766656820892712320621859897905177293071130440069,30992789678531565426005931521192327,270824178864266266725855626,309522350517454507020759435,3070215825937757376390993588621,132937080058837421430901788738893001106,3451282952444899894835276277135521725426969643156223606986883586208165,309522350283243137140699558,766331816322898932927898571385139091182633639487091111,766331816322898932927898571385139090930432060354343336,766331816322898932927898571385139976806493162640388521,766331816322898932927898571385139091110576045449163178,30256281531265033843118,34093528557769791254959,32322316867520503624112,766318296228415371392298121900854267247104983387025841,766318296228415371392216992270908636214097544213836210,454573966659204268369424819,287759176754973586400719284,276876482852898336198144437,301058836402119036642308534,766340221295320181918330810796260794288846235227271607,51428221709599499291925562413102839817416844044308235630817720,51426750322304440094275225310749353203020586848926180104876474,6277862084545114546634569117619021159553816769313702818235,421296576079449385414702018449097876095048553349004159542365663676,84415876746694950045612314105944191421,41210530464960220437513503869441192382,85079760449077773678095971536792498623,75110144763119784046696184388976095680,696981374021505151412548125990340011405761,51427363404333155782694848049820767030113237668665553096946115,421295371513464269552614710602017776500485319628572922769241944519,6277754313779485539010499339510738714449835379087939875276,1361294976529536858080047013021757680988621,2773053392567967126222205530574,2535602251470738842441755701711,1802643820646819649950811075025,23204037341696174039784774274167251,28272977359455305972179061455675508770945753530144062874305058310513373689,1140867475156846878689151644268803955821475770120508085969567621722573946374876181297355239935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1835342656841395929520902656729488773977307604307716623273124679555954599056598569736563993806199512470369768329317381609497665032369574829279057621058694385519615067714199053607965398168973969800761470997704366573071249593273892683098512381121446267703767889353819985632161889676306969827804251553705668844887809224285475647068814804750927344174000857249602142405461651910431133033158713075905246992684164991642545087203879133886780867029647167499215896797447127062058289917793413866661548407303723982840941923419838328078768019206597772755130056750540917719670037304407761126100518099145486108114560037314129792986095547232360274449360210243312910653155877999839519870045582116517844166709545830988426414863418635875593992433497314196390862566988489552048957310654078666848799853734530683199665287157303427433111008200619993569110445398381576986400196034665961885155949098127185464590618546786705959869317892653003317469752744989976648596187067685056098891253268541471853103905721570911616664964929917503111367470952055949578977419407935450065870037338934331060577679811896932029745474523066440376239027612922305123870682112337073403670545306969313207224227404403944096231487834548925065658454687472328462925071192127579970711859215861650356086089965470141246565244031879336980530324470834481529638356517788037527948255657930054882554103576583626608856397867903150216633388445398042575225620387992115760848605634866422857888142913700070663460638758012099101668095710464518133165122798629724327465829720715424796176630929158359340469443854172618079093383304851614742429991675746218096241154922936730726829933668409247062475436290991564244773716039382900749035360495486313492530473736573767916011569726871067572486087744647121918167012951160672793625570329810770359672645272997042182287630783710790710325935933687106377970407035176493903832040297024228130659852630180426032518778600438921009012160085242692462277637473538794060222893083305398957741963375254247665167463648537030388005635776801097200565020903891557510943631046456874242023149523762691187415890384172091897565044673318953057682177676089559177604798611699342888820485734572317515134587082090166365356000336028120987894217653537366423703675407269697582612864543544684756305867761415315059541207090547955032391940740513789785115502406387388732254912291468650173273575364506630943259124729414486209334913563554914989331036914932111365648953262433358466878770532662177065568015143886857950987317603192713260129626649623438340763455054011460845524643758315594591881008253769767402024870379594681643477743544357537669830570648024490694868682098537807207074514837826083937412506892241658273234722742572668968133442215726364538391169790226670657408898521075413049881533853375960825583940139578383733220788054291071873584695455334970885419567442389348569752576490767498652488684208096906520282702932847379505808243852951839474421847597790199388198928540774454902703887824492849370899706878703296213176759380206997401322891819157477049125317491676507327096350647295713302214650154688429875277933845430245308314296102020865087436318859884198631913851429804556918663640572784776221083137971215152328491944)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51428123456269815016513094531936002783539602232357656441795134,4326845520656268923980413987242305988397314630,309521759915375184396989014,2535609512847850733372249584259,421300393856989426677947148685527934180310551179101103270382678664,3070159005391055660314035794577,766318296228415371392054673564493432867484699758834375,309522350427382514473349833,2476144861367694263810945626826,1897312203476220407614346548447853120792851758946974347350455233162010063847076576,2816295215745118278512722716073947728431701867843805847687091357664038720284799717,3783299521305122719464814523111,20771653708129330714983746105258730,51428246175653183530823082742438867562450238897626817565700845,28272154979053443783735432452676731337876592100713496354800355508878455534,6277739348002719270572592788580122583230354008468490695407,2703807342501048123327761396464,307104351286022946472637169,1524632500164478726214872552871754740675315,15416433952269241792575319038178037,766331816322898932927898571399647824511631661118927608,309520579377813059704206074,766338759927525437819781166243960632850766886193214204,766333278002964003490544700278427942950713842264847107,304682366927719370751423237,1862087911828140880508190339846,766318296228415371392054673564493433029614286344172295,766335836478333873365005526321058286718700693453419273,6277847119135507894145259332783031706353548295183338451723,6277802214497031874352623735137285011595596196902484718348,309522645683385090199991054,170161387176995478250362725197010449167,51428123608931334722219510087504500825496530541015789315961616,6277859092852690210638767600626879849227192691368903717649,2525695108216388159634749993746,51428123608937181843806093625708472641613309305512488345154324,18700085399876118528007435199724826329117896140862616054545565787556153877817316979479,6277847115115664762194405457047353857985051524653041201945,6277760300090236675111144773138111565261428129917209817882,2466271571725911845522662109980,6277847116212326213521865251390529755174801068979425522462,3783299521304600310704133354271,2297546655961941723015124703235025535338348861901467144948794245760539676058628896,421299188653489171395685334090821079055908589039464916925285806881,6277859094680280979153393971541769308826992572953817133860,26861594252739836359461,301055737150991461452952387,28272909946428218204000479737653813291097190498318194239447774291601797987,51428123599950041473168675719365525840210693558142318413231013,3909590726132741036,51428123599955157621059817561023827731558865037350261876994993,51428246199601350118352594710165752895468703314458575226713027,168829156612010657986584906906528265159,25317301314020008175826852319842476520273137862716347561633219488005321337536550941651,206050947998215570072203844544036320216,1687969366001441487210405885770121432314843,28272802093475303357840557263959029726551351673748826524938662784519255006,307100218566832089459209184,6277823165487263243353979422318899555580311558621373019109,70000501373572423442276578723633964564379387574673015823767284545919116554150898273048342440258712563,952005534414408046915815484937715288588165456176791106285154563461726118033561584776190026829885705696255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1711897288817230945165926640416967143899868550997929631340990322235818265849610708697676766061942214075836455733993132297805864661730866321939047275902248722146359040725404268356381370773026326151421171259559075224076455684844251197588714253257995101848025468349109510459524345856570746872472501326697558303367225412598362162982628445188189171773542412663010591300047102097448655814674604213937834029706939204230757324729621275016139871559325574207540658679238058504149078405541286343223093087718785965426312662661844838194623943970308127092762125503314798141281046814569955229575284319370040916529477370787058488450843881530677806834494087898320170703857659851100500704407416794477364500078681342180110589195234841187540885805002154380944290325280050334934343497125513464402509742971055150635472782684609056774466469002237259396464580943505103422729226730719800376375101922452827516128507934028434669818241544937682478916784053802393164181894263643739407180435031668087511699542399883566629169982988911145419536121670310456685783438764988690498004568168034809781788428808681396629381570772381173301296467708762482195419740498383330429840066506165314616723709649090864150464793418944936376736698401167735118733123785737088380480137069357906496604372067778922249947487869488721044354625068512536527798738346987646169099093121659508423184722105654305220850050262593011161975765012409606836759719704903589284596338604525882579075611322351874458871086348198894907861351388883103016187926780753133679775936771554590684992389897656486944961576048345456428802802380208119280846870915631259008616328433676370555705599478405327015580350945698076273406445620925357567878453387517401269266394341664947871800543077708757513801732157352238278831165831386163158141774631443133679042732100924873942372975853243312101571844052555165821981029106692639005490398636216181614245025186595064171881034169700057849204178071139556609153202763823060522299233621573435115183698563380586876758237700308647606259831405056172755583072232873199064070619781950230485816741359757946224683029479892896266663279143197434553407302363636174158611274097172962001403147302401181925009445317441359348273635036265731524981213860189686258686790414254931733522166806142467959206454611618284699178920005132563528623053583491406352777680280053292386905437189088231795347080977464830272479945699044166068233887043240454321084663164331939599967792057104880536195922882603616936193839117591929864014408933402086330795103950725399997991198011424009526871744700459728943222195391254894873614928393914238843811525657768626233865499622421435649075928050944740745154007475921223617353603849254886124090994324120671167237253486058140045082778981850216457986903328667768433798693724685644430955599927374354769493163906559291694250583114841929863244928604593421320335277477303173274670120673455671307922786094464649199975751622389840187843360527991668354622143191492890010959153612040912391013432822253368219569908191406393849119256380351573298836787172147175667396660968827685278782047982897125)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [67130557591647166846538534064950391900,1897312203476220407614346548447868831935453066153588455591839949477216692896052317,6277847119134526547017660610274112041041344428483901011358,51428197183685996545044213343915374112424741343340497166808487,598938176392525530958235143352741496927657,6277847111096267541697694560153845461101787820376272025058,173312846951739320985384759265429910080767317067090587362895132953390223149181858756290876430216832904464749802986390422361028095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 466588933545124287691920552005513262812683094647447684784475873786957890264731482296622150190820197238883082591702464762945245222389188503398493572589336015375417383160337364584851489223632483931021552417782842279362447679779659482559885394268592603409439468706678520012133366274847582678339392670771307750283112062897568413492370327608925684237530710656833646457338597200475948959226579660344691631805052074749458872588974081904124851706978622371521992682069297653903659416902777263239330202782769611234730595110716741446672001626031085099718567942770913471478472654988292380462605510251661204053052583363945986709230257448724667102559404105568438850429313979963854127061818745481462420917329755601153024974902873071869233660569029310639966525933971501344018693981503289794589484546862721653108788164209462836258622036085822137484175733463563707597292577739282963919127083512589752533380517043244513419699679247580110308601473174005048297115140942294773865278019548186778329827962063384861362380626070535235603346210808166541552082362723915506999161785778548096500447798127367864071122858948725991258539155434155468995478242178671788900243222516899846234342107988051963968974668546393099302220968370796745624844027247628513090863444934030367227825951345286668076435894440010811769132536714662491371122125274204025800350504488989616120926414060740294999066831291699095377411550083395658568919983860397443600981922654871694335182258864921364134863147212750702315606723736042062731911606021427681527401870771510504472137415167359902302456087431705201818021587319631706655007971302990565485328015986085815644543038361899600479739168219154234810798317918225318809716883778592234733453291583720978385130721678446140413905945988859667130188109467864986868781177489499461040150747141346457313057274613756685162132857570858050623111890646875997567251750438889491013921477892969588641091240370628622789150839579656270700836838657951963156578574531936980099308486856695707375500802356485325382448613501310655651180015709022876839330708861955328828106994523165388199984918450460057741858984810942742557191826012984570265181423929488175406115610193015718306630873607491886874198420401386255020271019299604235951734317838807930502697025708882041774627909883076942129922772376941243880166010371832645452690730608869279808788180430145586287975209707644644644857300322754785976859354874600540434356875347438086115955213362941788247564107204131396826163853491397730258648808730391817891453102198097717312850549921683914852572658568237238065395421423762122550729992552842311516500098973883719586256459363976385310328904361030558319811579207169594485481689140482118729367698493028342330102647100436717577172137833660165986453298596383877645169750528927802278973059131353951930812103741414044750983259705478608550821595669907289375943513792157047680270984077627375616205)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428123593971770096243951637884397189534976523503582676661869,304682365702623729241568879,307104349664727077663749758,766329624471916239843650567575102647350779228672374399,51428123552060287374787812589705159772703546963154250541446796,31141382964436661778090,1897312203476220407614346548447854582383697516491600581946438797996861062185006768,642526221317092234733374724950148107417292,93545516754567813324842450413666610725617457837830,5263574805029619586935805599109574319678207756,309522645683349901532935986,64475022564176752030557602448761730869,3451292826878388110711865542771767126201243658811227890553829480347467,51428270743478168686814021145681213899311661469548068358993749,6277865080990987562754997124125059930518153148369592530784,92084773511370329790439512787849508299666406160252,83315049791283420801269739815881007802469359335297,573439185504265489785087002839700553604145389677132517657358219806049707340073389496489618040129353201563,173312929563591147555882874835295606449457282058894574157110646492449056223102695458815838863831676837490483838290686316110690303]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 572478517993043349510443004120088298152853425397278065857683922403835351173381822372787032352211658617790065681641294105883330631919294174742011585273409148950573720211146232219728646384627498494974581209037543901372213774922562285133349688727878502028029616142105688948915529544694681882760583635495556991554841721717169510189983608844808704799999234430600498834967618225318832838752515186347098675459025934371153462347015578260320787939094664125906095863536270965910248661313006163578676100049858929764909380592898253057828200033358606827663531133624722422748520614724859001971012062668213138106558920134942353894623663761155385983051599273224466812496847517853347279079141135964056922904846291317869453941639321804711905347896300268344628305917158134736073532905746190774088416396903018673003063091976628818819259635939843913775011804545528427876547843901635466935499593557072263671260152375264734639250991457945713768708156837153206754370311480142214002303910334054645580159725133725911553366881048414171551962785222442408434952708778289935623463769150120991002962333348805531993933584422936275801790237560792382290557674204361900613808616611620784484419162573585135062212776959063063327971122322656694349821269546950263931033209627354017508346895232924987665377198795823179426640190218205302817547518432519381076895490569305809072540626966702724485910270602310279622955988272210389145163901072934709207730790076735144207740817546005158433069484512483162745405903279476214595486385999028425884353678792653075570377079494855932440818626894776907345813988486393596015578841794499947552187498582727177918679811528466025706867980121931335286660943217951700485510003423153220988758362461364868518080914134213571700706634543786649805930725821335084883301336017890121824941330942840549042250280451594548771121230657570142967108531157097038179426918513822696042768479680399058517595251228286287527503430721767233725640947503361833499079948763084998670124095201157933790472510305719963368305967584976439944325643271993893038525042130473299677165435618225923690515984510575573649317767408443604346970646428048151600677449855973193142405111117698203638312601607180923743132769559853773212994091384811392234403619966792023572823465771212190998005606606799661776504927079784431392483157087963771863950986985177705248413179032041823194560573309967944771191307119132738388754221231469006850122518134096589281790875648766874985031688805497710242610425516570595132729785397135733208407854498482403806043528433382908524037917457109898539824302721235048999471771006382541509589258868893670797944803272140407242740094557928402882967992029842056167000634601502665713550310445075712254908911747287704210902607317998627328587480898238626878062515068627375028311103937231500259531957854222839612828057252783092509055858380864136456819652827039991660390071721805052987262576306283043677579377710126367512010280154062918780720)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421300393734326927146257701653788124711432668827866112374447945791,17526121473371511968435389931468881,302259497341767511475599485,24015492190628864679039905976957057,766333278315266993073775919521990036661012344302090371,51428123617916646476286799347963348327291314260371754366417028,696981372074324490308398213916762764523653,421299388221026838647684216882759310860420198201373921930191976583,51428270743477803311399241908076655201444417119887679267682444,6277712409604673824512956300388689339451384994841165707406,3451250034920561493503693346821184405461909734492013391882837562898581,6277739352387491818731603465954823228065312345441271429270,51427535037847422189571308918319341646871027823913064648292505,6277787238488505166742368329052124413141991378587366078620,421296175129617943592335455464463657608667547169844376626315802782,6277865080625567551931874333327855650902537096732597434532,22068024277871707647563658317740198,766318296228415371392054673564494466191397602154920106,6277808203729626477568080041547296118935773137115366701230,3451282953047452621579110478803313162391686349998097392077295494510768,51428147976199565264609889756196224746056766041774263184537777,46051902816579983074601572879769216391864848842362449381499227870575507643,6277862067372202671828828515538601020497724197800826910991,6277850094750834285786439207633290620449434500305366956304,233350282343354756218894610,6277679482703178722449029852617727325389010596422869203220,421300193063335599057382201738039363169006403250340560527003367702,10385792183277394244725372342647063,421296577109295368342639092333436278311510618515959135123061225752,22068380863841272622072378266532124,153191100047871856355213404225442553777140344439260983453200896673467255895148792205949223,760327965098657175996471101319081501690358441640737065,421294366539632542626768213197791858246364299359441012740349901103,64937936960452131849103936479476773362464356672950987856384827377555885802138422963597671367405504957253345884476,421287938640317973252168781350204195804999368511620074629111101757,9546332934244780871537066147646442232557852208519872724240817899515532244433874127720909010909505,25151356629110853625134670737815874,4543804501660824354739020026657101,206047540632656930526934069142046423376,2169128477774836288903786936657,84416120145513713441944645904632887634,28272154979053443783735432452676491748515358202550474182425599372738214231,51428270683601542731594926763902619991144197913861578613471579,21156302945710088985654632852835048383185813023546741964601449624136165242204302565359579157995656010191782248093752306415982,421300393734362845010541374638222515041723960059459630972993419677,1897365582355610367903235648528132535573198128625069674253187067537331006697519530,11630833819524617723377327496074260374897682761757546493000334675889769169499622283063442526442973532277584398155089824488767486147180983,15543241089980600315876540625007734566546729295320961655808648126580759111040712522206,10170359483566020094384308104366947776659601889,11630833819524617723377325992878502036039389269966925565411593435459457590664038753333603388667320896628034492332295273038195426692413951]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 27120620870658424126489234554912487196207714752372926950811149455476591299228308354847842836834516539599348710934361519329252701372534940010995878404851682114956859141599537188556573108213891774485420815639411225790882293698551875290006563953233000814246198062414995744341077367637070114614331426661690270826075002310066067945146414618955421640509650069230923887371907727384074150327686924364434393194140540667634721126928491255842627486091904604159140320663789810460351352533559341452339669546773770459167495514000947174548230979683203430638859224005764581322210793009797576427994684215017798361626813717395834800747619982135900427845241273498386770832793035077396134171641860751177486174731647569577411565775826202757601929584254409417239674237967885190347178013515956054938694220573891476858053450870725707008723128273662463060464696965153236960465259355066642703439298697234560990634196536621795586913054763103280861227079221092754453796447161187013510768171982496737370311547204569951316000921166168687260644811667623367102325836607021575041910905636037549451425039383625687197415310978419053385187987103027190940648410952120691568719544011340531542302241947165421368151721702294504052759447719179685767172817008014308408919141428170823431192046930454676677175106157071490604676212276572741602807046414822161858375115007030565153911165502403124645084113497786914774671787019158615712373666796108024453130802085140952328095255507975789082701931324300772908688214279402980524786937586965280051168056538873167507998458767609387117417182601745453161147268315913944932868960469130950824079636834423595471153410148592336744503365605484047738775823978699552848490798889778570157809505890617517417739828660323995806974905072192528406374244247117311366935084714129293745354206018685295235409367287027222155723092320128458195510234954253294543558994824716259675040002704388596406541638835500839947979579914423286933897329178791700025754617369854757681055199916717558798140241332678530190835384478503548596276441907184612817358261299862449164609880785198245318295431578238529021186901862693233863707905264791004604888992009467437073540620120651233942919227259987698800774574289125324599844716300019652905411590697511780091581673505320269899584057428032777541664980357399108017799348175745241629750157153785180354291170138134493736988960799244890400437640732602128372775437470126475458624785652426407412210610566436988730932122942803517564794661790695123249351382224565184170064532517506205725866307135240180387245833323772138974320722968457418063519603249960425916850786193965177045176717151031834646669182446471443958547986640709634014843680073327875234711738914352301587866853717733971621547915151736777062579025920408186811590657613455994446203808053830505725452704624313374752493195989906891100843187466890907581993959112940036173665873728672225581890709155093348381594435537663911512888886920935140926491973118092513016)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421296576079443398738397083394338869073456469127776815127895358042,11240925936147843185955207837547173095429618271,25151356591633120091309050243627617,766333278136817475342565054266380978530074185923181154,766318296228415371392054624040843985384838069547186787,10304702158945668765415752420276836,7870416793151525603732425051781736,10304702158945668765400359257487977,766318296228426261757997833703799621465096421371165290,2416744297419774144188091251307,2535573241531253212178801408621,2535602256193159370711052892790,3070196483124643542324197964411,2060165574029902636108392839941,21614088738214712134386628059960095707788480530313589126547950212462007625220497160966,6277787238488371329599417298349864240942661808695291558677,51428000985348669925073873134179834351563095358912332045892374,51428123584990842400932187668834659366600813590265417319201569,51428000964389639472092409565786661708428879408082677916908390,51428246223543669718099994330872286409669669736686331276704691,93546230378414166304782988020755890657234578193334,3451282953047305466083476438856961075711812486077652010730184462711735,766325604004238192208568455637221995023163989425535928,2179007819572186580172700564410,766340586447945316470748690481004823493656157451860923,766340586447923513808061001040638900736047145706470332,281713662087026933195389886,766329623847457267312482787116415841643433894652296127,51427731233205114308931518704718614241787825166285298021579712,421294165942111191222146477968151839870417976743220297644174097345,421299188138504815861310371548941592400453904556986726178379676610,421296777706831685158428646547833898957712303584595654881232436163,766329624382745936791063278745794890172472149845359556,766340584396020835292870417326463853700404345128238021,766324142993271708163353334162806723208613295319038918,2060125676673878196547737533384,6277847121327403423879573845027602290227835457654194846665,14419118557030182048240604437578221333474538895058844691107153263577497393418572594141067760679885,277154422952952320513886767148967279566,766318296273044085708671275129596985870637256649620432,51428123608936084290297733641331255951457934175340962872966099,766339853645202168512020941559505274855496827915942868,28272909951363526206507355655698227935364681821127702622569004306714213335,28272909954657348100317210106160093990785900371988769158132716343492230105,766338759124660495059493932672396863172497359110552539,372367600248352166950616028,421300192744414879359014855805471797101407039382670418936210013152,4152253083317277968782476400915737019376721210174938976593300005993444,28272977267300823607529847111528500917684376903995348930538889184681704432,421300193063173951859119738338690174299875701192434442124158974962,15543100236135195518377876167160744523543575597545985884553890818926392937173794569206,11329726007994533887701495435401081423349464055,19064721230233506073647220868322933184180999441624908424062322867649174772697009208315,51428246184620956953004743140316450820047949093487545542917119]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 111421190034444451025373717240437930753812353872561721102354308588498903057271263302101462245959179276481952170846962526595310042790696587917766221652656524098498636446005346184138341948790400825133449333083801722754766338392310657305356879398721279806651960674786655969475468489568267904055499208441307623339842184262883833430345914113839579742926987808636372847628513751991634562528487314397718413783979558985363890970059800378315705051185983464739827557025979723538059350935866537312778090487249072726955224101105870365529495945590363399507080170203240102074611707790010679115066641133965016232102112491595005333478929880462589538386537492406401327658823537903955975589116728628731531888947508811090193922200623009049192474243551768245599187418910456775357519775770088091294247430650020607356314648246435420742235774138283874998207074073475968923608375183311395779815219850587634022601788180125274522505974169702662323700319753221468784017942036033537326597709352442637927237702911281462189261208778184500952280036345337473467547993923451530709786963369575739160361727335152703664913635523540386715594500464407370430769644832864329764042207941035820092562148959956783527875198357398233048569616452423354774008048934431734314863103882522426104188339292614314361887751754245313427769779893440356491704573228220969199852204089735348827934290254020553694714540931098052121163188610925689973972438512923983140638704912682403508918650454342199613286185402949430670232232579696730122558260811388064019740727580768881724912034077023266125312232524911596077489575313864531794496446293323090925420174692792947880032516360663812308566161437736605555445698305187171001892063321968039750217075508966071838486937301898518139714792624274679799620074828660080418112251502619631595647529651405536936583001317887025454840832155205596580515587333357338206603298343661346688371580384770077691937785259185132787395155974830376767875622594566031852372202691635018521696379237975363432317872707141240675361227784383343161841233877722674403507522258519991703789007594414413031166189585388755102467058868294641892112779580628668220940247909951784269303908937913623342517779517013294265592937329089239773978780149086558373831472694507567683808097829501932334148057977539367516232568674506527976454043381963573731117042793856613616723286446168817681085577680327611098937084147863665000955183679643663568016246370828550432314609275344296102741547961663434549293925964206609718677273810309328717177145790434523682778963600997129079133028920651902073624959487616386328868034400798205070838583430354672724333348140888495988108575446616101368665494282446454271869487661190474798700767645271293702063741922526045830361372384643425556928732136610606893516067601930230936367812924390208839344691018593836353149905242218185103426272895541131559728398853170494912714066919232590038232761311706352376450333250564111026373833943906548649167948142149211000760121531923787724982897131021694034506926530337681723583366552129977321608)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277679483799572597506531983902755349508206009985980054585,51427510458053468660969756510523972960703968127671693796064316,421294367201685582057598468447832498156983237705983766455945411916,93547434618654886958432622485438004441511443709378,18600019414466515304364423460591591375318465991,304685908990675565065715148,51428123614922396022786399091143707998866871058693560959647182,421298184071976304026205168715201203007997622002321063373830503887,421293362203354880757845999464836788017005134635554232939442486736,2416744297862550051749718408661,51428000964394389129406283014964592268778024601412944637869526,1682441102953463015569633340165081523174873,28272154979053443783735432452676491749180134519144510438299999914764582363,696982703330749367416413051001920742538718,421299790715664670765195309504828278139199085215430986476066979303,8544734532581000913240884831780286836246777532924571362635236509440017127066189871449472884096497,3451190793341484836881766656820892713943551392616883349040821223439858,51427534977982122515191484926271879346675416779732034019278323,22067727163798470253404377688849909,421296175129585017056527989505577100690112244456580706165163703798,3070237586602510439711037308408,6277862078334847772246122687904890902320216532635702672889,93544713895070235765691102394543764110308757880314,6277772283674250161570828253508768813891488872140262227451,93544713895070235765631667972555588712526884781564,51428098936341161162291364786554333563825266460575486708563453,6277772272711605061153534081142480140994636007949466877438,421292559249266218770502367215883343006031730546593954110236933631]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1248739387288563829258202293842941536470632267619942652992083919396091311080152946323368403621487861800606197589970228904523078258341180653234281347082628190047154603568088729769977157316824134773874243602551964498015998981537162679700808709167892767752268119348643805056742653594842936760113036371970382743229068610188840159530135000156791686502714381378987270361576993544426274947359230454557574501676798494786597733779114113707982692225580468593313378782944588287500824999781533048543026395534644421774085157396758512244724210642554996592081537966081017012092661011548709017294211190376467072462211382619995001480874729232160798554362864151288640856732706542611711024182127121468970863383382155817111401173526367814193283075629292768622588421651168591493569060074508038828542601169559124418688862421130255247917803848107423751183895921194565045892441557818572814480759407377835804956347220254960733189549209624135343781556587367765660299747168506376042746504403723630769377561296608843179290270283507424263220372245722420177410712220347409800185394384194672340506940402363792573909858415102485609886347901451830234503353548342986788396943494316829652430772186390810592109063495670648887435722153122844052760774477639775237112052054448811196000042919516954100316610171097213132504253852797835897689699140191380685414628159609620653472426223002242074900462935677916359500655091305116523278207816356861386407514843796822305698068515963885950115918484778425515613419064829845611264255051902629456063179741940742855175413843603818682847173645302748982859543046643424438932584453921586276391684502315362379954860772868953599360215841978851496795828957340691320406696301608566822233144452438550813866617047440148494727344262248907380754572457594560867488256176718570459344542508981405038128992300984581939035759084803110276964851877686727359776264069251589766316248463332550717603513467984952212081013810069426300725542731855873433140569993553449120200071857732035221259700551908310791494311782432004300147179576401139701903843001431796434414182788907087962109282788234417753949529098092235504751906025893302682895282159581649692553421730417270163499013036643506505704319740040567746478984045637870382202362477522283797908058256651901973951621968467406887447726334826966402331266899322239267384749643323070824530487966920447447346049997497316379673758804904879271980455737648879999162715986614851539397483848762566491680199304520478660069961002251665706367182750627368644138882388067124291251492866774604249724984017259395977494654308301444540420712427993067585715146460728770975403919886766263344463111599639412218155803522258121383795662666276426990025255178138237414496342233024311779084040172929910784620356539586555026394990707120063982067483901658747477783021312387093048654805119759665558145675105874942616503781063407246353117638832504331049919442962004323667960153846890032)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4179213025163614475800172589409544791978694240233315479948549046451712,6277787250181544126891313437021190794097250181873462033930,51427535058799509528515438042948293089322305120505148797763083,766329988509166521794167639335046711985379154911968796,51427412378339218842510497981547459471104704110165862238273056,84415146381806268190431312755964395043,766335103764880843077536809306449148521519734557392420,93545962900154835235394649302028627259836213902885,6277847120231277195881396656374838665690623192912245440038,766331450010803852697085843011416209661333458239503913,766328161632103521288675312079633291182744340308311594,766322315625570534553847069981211732892460608661110315,93544713895071565156005585261515765590939225439789,374785746963422411935235630,461828407236815551720832559,251479742346921315980721712,421299188408253965896554662804645332893369640340420669322344939057,6277775273174734154000403920693279009185017010321158979122,10385851611652392138856957937499699,33832327020622881808973414771342900,51427534977982122515191491574034609514008044761183352587173429,6277772272711605061153534081211841055692419033762461269558,33832327020623619678736363153407543,421295170278388854187417938036316245442824198594488890495298059832,2816371211260721472898783999575651699592640201185269314135291527846196573041737273,93547300814183695774693773271128368551342407827002,766338759927487322206596365767682720501449613569834558,93544713916851630480939324296980753903591131332160,6277817185387938694631963862361766263681807527617353891395,51428148134848491223177852195193325706373564678871775163334215,51428148134854337229727175806866140445704429810950398893506120,6277769288691841340917571504531800990594086287738257423945,766335105415168658199259610322264622843617385886662219,766318296228415371392054623993686875363924448728464972,766318296228415371392054624010619215680273929070853709,766318296228415371392054624010619215680278328727977550,766318296228415371392054623993685694736255137182629455,766318296228415371392054623993685694736255136645627472,766318296228415371392054624010619216256818245868600913,766318296228415371392054624010619216292855838980587090,470665730144187232496415445095844408201457432350997374377489022547,766318296228415371392054623993685399426196181988458068,766318296228415371392054623993685399480263564625165909,766318296228415371392054623993691892842263905739259478,766318296228415371392054623993691892842263905739521623,421287938640317973252168781350206305363778335244931092615893499480,2794063134611553568991397086952277091960747254818020030443613939188005784823938649,628634167647023012543292486621351192772107784223985152895655231066,3855693661341181808610635326225157389390121531909756587259954245090907,460792702800259996243485630000500305112131432790760359390031167069,579269030927386831278643411144630758663103422714280226716547333726,628634167647023012543292486621351273951265009327901674309800050271,7601944200991037152828793309289544169964482204770855861856,62275126894518576355973474789699886419227152523236258102951523,421287938640317973252168781360177057201398652364737775914446012004,51426750322304440094258884443380988427897877771523518178311781,9367379064068541117657609084566700349494026278264569740902,51426750322304440094258884443299779541977648455657895448067687,3855693661341181808610635326225157391986339285819813428937540302847595,51426750322304440094258884443299898403570726364047283512458860,421287938640317973252168781360177057201390189884000473510222544493,3451190793341484836881766656902574441251569205858313931378426878672494,3451190793341484836881766656902574440277775791486571666023123648298609,628634167647023012543292486621351273951268636105414561392852614770,28272154979053443783735432453345878925719798190197204420338109086085987957,4071373234678386926967971446921314438673510655833992543956565282569847,3451190793341484836881766656902570452837335857873760132564292804951672,510157839519896177508134705477220820251718451369142058043143765625,3451190793341484836881766656897128593422592425594474770814931047956091,4179213021346989486146639507269396284681378192354361003274802148720252,447628666341690347906245876540041501161398809957156155479571349117,460792702800259996243485630000500305201299383836816220604022439550,28272154979053443783735432453345889820738363339104750223089776104317959808,3451281304327964720213806493357804069256579885241629177040483699277443,3451190793341484836881766656897128593422592425594474644714141481582212,1043058414621704213042100199191929545440280460562081465165434144218752090706322005792171572869,1760146308231223394560620658884060221371403673713237877332416169870299974782540599869124951686,510157839519896177508134705477221469546317296393954721532591324808,51427535058799509573144152359564874838920682334574684872785546,421296576962175796419513761931035044834724187198574376894667832971,2794063134611553568991397086976235488658351894780676220217187302754441295266463372,1450523800896222698159399077821129690357362983235844746040674580649600634192761765109949349529,6277679483068777150125435329319911692899258727049318514331,51428148134837895202486395081008037501210393947998792782855836,766334374619884619285597352371654078073307253425192607,6277847114750244642476937324173571278650804586302361976484,51427755738166528869380526090081788932632888606825134089977509,51427755657340007203187093846616264093156408037896816308928169,304682365432403356508798634,51428148089940564903681057433790908778111138607981903346024107,6277847113288073982790078324996541995811191728194278801079,6277775265867092151985662404465974800465834468867801759416,6277772279288630081645775980444899189878764856383588679353,3451248393433349273963468256235846296488125473631253011525602265939647,3451284599354792290165029785189262918504587586789725811768191876480719,3451282949230631451531835211218817557586861730250173859702514935807697,93546319581394960427275545699524137713110219112148,421299791304247721087535984580962549037755488183569036401700126421,3451287879315692926866461747711994029147563527242051467434032060743389,421299188236593500077026519479662336698625118312574828957048127206,28272626787994150649212518633075610851207215197296304935844241583947661032,1897343866038256288713514472892035687234841320228127161412179737728314403799744235,51427633153479901845502513970302837711866782673238076589227872,231609359078617103427212824302275919648573596456210904881700245963367003766629,1154358758729271498817843401772709583306599,766329988509150184917323066685670939332969241228132221,54642171184288372547149154851079562127659172087648335858909081,51426750331286098718762619646756257815351046846542681998770077,6277679482703178722443711479885102401135332920386297053094,51427633150486746358417129683082616849049112224124049812766631,421287938713895720704103380146892446037673995655926669174969352104,93544713895070235765701005914857740907733289680813,231612009335734297670131879351193526482837522264107998010345200383858926993333,28272909926679752152697629846369567774169186293303871965238626945405960132,8544958627428523485201383035583983345863369491653326355602843795870253888113389861048870299910139,231611567893626815140987781589875540047944906985609063825914300116485348409343]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2693156734891745784365050570457978957102762342957305798828107923490049462502928413863882478245886759018754346506953291934104067401864939225679132186994738138823031943442311241177448086962688426762154157860413400318950706017512883464094879144570675941532963280612913562786340794598247975153981529940749187438779324414107400936506375956257116372040994916144785561889668379196444041014172153920503244591682363955587813986199819377532001661498207906810112045617598365844536211430107850633652655323107604765080508866836559009024127837231306798542001538166688675191006837484483101133086941294948497750192685763764604030215138374995807006029629647339261958359125091061067113041440048926329417104815887502008170557362853622216898234959438122571016536808884669899583923280293675034674313470236902614090151913393911079120025210789261437094732226565697165975511695096821521775935071978732207196647940496820180843165944960629375907008035532568950294890546358991057198500888611216587093925422757354502880682861919485029771120211349960677954216699542673234556745259026452896804600230939030441151053219735920443202626196362576173448225974770910144636616209825246586044711671782587757207514087948361437677567941465592554641243693665409595112540156772077083378352470927648651907774990113896708487475064739554489007894666245082876815136056384080583210109852413829674779365483613931855971175391678809711976449404511221370070561513189491790589847582459417571040485145398279159269367995494491942150627132754046055750354678278757286740876441372651656275878715372443648326156292408281747934451911250060106424865846647312905568827172964022264596523711126905363924224988437865606863683862057751621333843964651259009241813372096613435001867625058913531968567648730524567111339567532744341023536143071955401059830715520879823919582711570902578067692113805163265142762126037284087156250031088258152454464354612355325336016980666447838641501336430997154065148509359642201825250603719381897626603426017568976360253159775433993542858080819083423025350030731403932387091494750750306636779242562444417680176621729100940057359204941828911854202063644402813678789118036466706623838178635468996875382938645822037356341056546661674959235602467433841013692054141441678187975131287621170386097325637846524500121766752143732449829213028491754198294621595870683772028001150781249640223606149793941268316499370405737280720474664059625328126155848290306781386273246134533275397523252985060376367829976495842923323445325535353075455553854262057470791712186973355430948583550733365609673145591046486116879412424982240657677562257410319703256658217065939986211354388138699880324070586775069889689468020453328367526975654344391574022437603724245218056607813106749512994510641321769965214853651940556715934506447464838977164170355925499002133846503741348575106904404024169734350959763483691858030500552809826360805784700605313019999762794228271991273105702526156060300496870927509150296394570781262113682769484312096468386288536702351288574254482718064220696192492729783883123314972010398481331248288130228531609053545072291167274539953601268546741587029027760521524808277623502404570628553522330941136224758609728993611212523981011851008395120621254309554372574363640420006096038484192391966961877176986918639382982255596453394864954967768499607995674174408311710381735663697652332451639235614528449788842507674607700544382274)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421294969141396144765802005426222247648346650560091086251373641769,51427755732178391285826484108471741251786098004539864478269523,51427633150486746358417129683082616858720961665028438824992896,93544713895070235765631667969898717002013613539614,579269030927386831278643411144630758663103423009500189489938088224,2009112175197563940494472963299579006173474,93544713895070235765631667969603569096834260713883,510157840378111641152118303282894162190075525940622284495839871389,51426750322304440094258884443137520269984138370724839237501346,51426750322304440094258884443137599512660255868486908730720678,93546319581394960427275554163628981250680602116526,3451281297297463642042293127835263797798214392065411030999946579198385,51427633057696737932078419860481626839756056878436932826481084,51428098936341161162291360797977880533747876975130076641542640,421294969901531893794368683622539831114284009880566026307108225523,28272909925034448462625969501783320154603015993742572984009235286113698303]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1344695066574020532737395792191088988566170983216399325848477722797346146869579565814098742001374314823628155536022176346747176949717682558770473648892085775505900600522850746706607417245285138919454294004080180987006079654989988303571663447132993059377886166198416544433385974666504092844980774770887549753208097022332073277898014550058063060828253219843067827776110519358711167508292289706571193150885259789915486018927980177679102833783926877460651392037195635262982151369246267450140457794623160508666813633534599758352240785189457963297362038113940665840241176310703213187577492449765297489646042187056928104779980803087522603236294022793579998199477136571191791210007995229121124746899505075272082474356301802690113017906173797363439694646437909363267006533948240625246338934863288185748033162699024194808307732409042820033075987597556979625515730804807347645349684026502831571803881684866654427817250149344106502891832298084764311700440286120902685329970261056496664060994275850746166813608976976414791542759196466116751952599189933307426317940134841982479262711456936969394508277322936487539643526476933979427101413673933859109187646120553399790798066212619013908053787498053708378741569860918984410975889232534307365458478459695828381535403271541136701615027678426839330647197462559744079195346452839004962141267580994210992505151193677383532786159319899699670178400399165952448297390138200555261259620782961515128253617465970265359986379161111404703773107543700381063729374733935698737346049166101825984973167089144668289178123216751382565359546122233986140549096586476190818461400690822640712736067218170540178106466271514394062418997748622648721769972560023884475679012773006904908187666246230690606294370905962788529641234185564594927972598781643291300296426999443113708613242003668774789010753271946705286963919699167718482937446234647598673129884964526158387100956898126151018953371656432961214398884063715881553430028234318697489824369571483109659974636185871101060922374948570806257066184446335000195373522569460189840917483667376983148515271435873633957819975368765200925341255671937738948147925646742103719405243891572698569857741330779911938161875118949178078857544136181651991555177347841675978405597243920975346704402655962405926631030644654566414520981341863227050540845628091491473874892374581712703166352454644129790224970496378947931355698421517312353932661226001757538003870153696422918204494805278750892801409834286687430922744126113580407540661885133833862563257104721976731226929816360565241426425364887729627998665473327492360646710574053036676438729373958931692933672553006918637693616287331117294052292082577045288598687089215675603581433421328968174681202752520998139558930534305603004872947345132756142350307973696810307439077473282781677863808226159453692032896742240118341992382649555346463004562332118744)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93546141175433372182290421877882800063788554273341,11419032457894315889359334468747457853350265812,766318296362247067832184072275086516481510750343807957,421293362693768419977295130267112874462509135195434576061465510871,34481364113432920647118141933536216,3451282946819930065183212883167463674266365027913097537766948068541407,51426750322304440094258884443299898403564528221996525944620002,766329988509150184917323145927136212639917160097268707,51427535037847422100368328124196849083146449166464240040952805,421287938640317973252168781358183215207712820501899382601252652011,28272154979053443783735432453345857149643455407124174112794644231134528494,28272154979053443783735432453345857147647503864591908575147759300725064688,824310829631751823778209106951373133956949939106481365201903045604838133885054412554023774327769685083124,615287017505895860303429474581468821275639,3031205333369577137218870464250067003705626398306981330826610083465355710177952767]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 25195830914020663684104131824061021501471993350915205474555000538615587920217053821587696714243135530832538976382935254531562340266400920845907485564600766870940486008217338807135086592525718165613298938996973766563419819111773394027654749777332444456237939535551898914942142199943197006257836042014193755103599356438765955752897028879916017135777248323555397230586402034832532840121064040101708440435177960879331017820548034298022608719393618410254277550357846993469246945750369374523102941717658960848137528913716709473316738375825549123354480811560271005040181799639991491851519982597327230114458257565331869393628803440268032686836545258097639795146968703761631901282565400407878951116163694299549389176185524742289118292722677362320825085227904676441760828713568406965576926715776409048055580714386904524476839179117362551366334974444772497039785243213164622806360787283204733783760957724045350308323801880671958855015171481541637682518310683714194763157095985307920758621765360118326947702635284084923311889434465107138804881914115185859054715476015605888001490737367218450249457867514516265090809189966653469917470224553794343436444387232768514314283597393840443831591664597048453712802151140736792145062308807096352709312912594309319888601985371335159218261145233974925651146319183547589753644291055583513800693338611786517770290284040806615767113796045482477603118060634954565245800021829264965224536769107714792589010395372998030603540350192176841703777898399797831169006097192816055887713709116528774673592993792121373029099540691745578394990745554633354368338962921542137544975902222951381012222398008120149520048545038788452146381224947925466734658649503723672756740831300338105022274414025338065935477675014389627880440526929793896189871893093168183024279578115993757196952562690954497834359401946210412359455548922087222239696654614056033567399817441461160817639581300377622700701845519255749739158530660422514193665469798311055132171863554878208466228085840817321954373468410260005388955281157375658175814128584356201986309354745488102136721270317144072957175512887890331748334956161531778506821512742020894822323419248448315807793730408004588879762658375122521127782738139448760744760364896685422198115306769502372339265029107408400575500985937783440651656571601297450101009858451525624175937053770108806867687670663207760765932244569957125616600057830985437839549914641698541470613893183567559197566209262368692342484075944160723122489786902428174365466382309385447013648931066039254093424299816609629565386032758724538405661991512152613896811302413769123384049732587714887869277834345112234831506603689086822380668111308048108578906760871172218934874372974255905172848814561355650180007001752103408902072574562867350996359023226275027404990318649785983572869889143222312990425787492451394999834318472784)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1393924860582802232587809383392023663756734]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 447 s26 17408 (Replay.Compact.unpack 447 17408 41873445322465393434203573414362602012420972657123025035924452436246318213346860462780783578336407228660670341704564059319273871592708098701560496274169990079258899583329348193152660471518739223417709899978243909926465309177062054591077855104877871139735521940540013957910851144015583671013830237858713950714536250629207122017263940971856569639611215609865772715769761515868565096430741699858492192700930834809733485139646662434689771600383212071830622913369190778441497167887734933533216395675702225789096495705160865257140228006216944970044167189553177242148393765265824555049016921462538855645664372061754465137875372066761993781449286612337192037607441978158775682037044185902847561622369291239099153266367279446520162238719109009287374057922267360839266515156769308910364026050580511286030797939011135637183598546074936077034642734242420876582323121013154251802946940093986917394028114881202876094143798346375388182952208864825237421109081618220319407242903262505616140182495276739666490259233354761146392781197050111867849203376809631907524598715120178779377959839847804565596685346955049657492893738143505461061184163091723881722112338731445256193962803855542721861716718264196936164650925909795973400531536055399712124032193120198171982647143664106977874255126903769792720754812635814834777529154114691338033731262071055453205303247557589732476614984611861254536814854333805692727132519924386760355762957021739203174168647848178571191493909983882400473548460428770692456119944664056510599469810283849144066797117869051821762290365683435061779338812119277314656666010687181148020980886245304636417390569318924152387207378645136993937614891424007596795697344650544598777248490410834394446019715008346018879326292357826714540784324339698662914493811550071070767128316819651569431294339844576409541674507251586834219838299239772957077882992481398480266040421433217697386156615964371777053951708097346543347875395849782712645304675255103608290170187268743937982443401049609712938470792023757835494411802130964960705414812866148736385136345049454839939294500300410805030206554774023765304609518152740771452870096467976576640759735406929224434102244895562085105485567051944345782060110031875042108910989150579478451515725895075394915130793352925856159195960125400504339471882742487191241156406182572630624470409422102122562143072128667934252259842605625810850353137025823848987746317942419814786)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329010760723539460480743976179382842196841695251439550464 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17854
  rw [show get s27 17854 = 115792089237316195436329010760723539460480743976179382842196841695251439550464 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436329010760723539460480743976179382842196841695251439550464 : Nat).testBit i → i=44 ∨ i=53 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329010760723539460480743976179382842196841695251439550464 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329010760723539460480743976179382842196841695251439550464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329010760723539460480743976179382842196841695251439550464 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
