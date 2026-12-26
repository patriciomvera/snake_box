import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92919001391241)) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 7600770206283894702214)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 44533509398543) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 97316510998665) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 51131384569883))) (.fork (.fork (leaf 51129237020685) (leaf 88521223348365)) (.fork (leaf 121506840682645) (.fork (leaf 121506840682637) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 1318945))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193)))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 54428308889603) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 55528088969251) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 99517145063587) (leaf 99517413499043)))))) (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 97318121808009))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 59926672416811)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538393350181) (.fork (leaf 59927477723173) (leaf 59926403915789)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 95119232770189) (.fork (leaf 97318390243469) (leaf 130304007577765))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 131404458745999)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 62125695688745) (.fork (leaf 62125695688721) (leaf 26941055115281)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878454323) (.fork (leaf 63225878470707) (leaf 63225610002467))))) (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 1482805)))) (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 101716973625493) (.fork (leaf 134702591025317) (leaf 134702591025301)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 66524279021593) (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481642561560)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (.fork (leaf 33539064422427) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 95509714830349899516968988)))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 140200686117039) (.fork (leaf 9371806279240076607646) (leaf 1581121))))) (.fork (.fork (.fork (leaf 106115691389105) (leaf 106115691389089)) (.fork (leaf 106115691323553) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 55530236715013))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (.fork (leaf 125908377215173) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57730333745223)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 132506252353741) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (.fork (leaf 48933972369429) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 9150593986187843240136)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949))))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 140202699612375) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))) (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 59930162520133) (leaf 59930430971973))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132901)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 57731273482311)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 66527500755045) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 132506789404901) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 61030076604459)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 9372063017957162926262)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140204578693311)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 70926621089889) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3178773) (.fork (leaf 3277077) (leaf 3211543)))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3293467) (leaf 3326235)) (.fork (leaf 3359007) (.fork (leaf 3490079) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3391779) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3260711))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))))) (.fork (.fork (.fork (.fork (leaf 3506473) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3277113)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3309885) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3408201) (leaf 3457353)) (.fork (leaf 3490121) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3244369) (leaf 3195219))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3539285) (leaf 3359063))))) (.fork (.fork (.fork (leaf 3490135) (leaf 3490139)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3228003)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3391859)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623)))))) (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 647175)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 100065222246416)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 10603847710))))) (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 12214460470)))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.upC 25 1 [27, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 46, 30] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 4 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 1 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 3 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 27 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 29 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 1 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 40 1 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,46182978195468,151736094461965,81369497767950,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,393666775060515,464035519238180,94567933251621,217713235562534,94568470122535,367281180872744,376077273894953,376077810765866,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,230917039886395,230921334984764,459649822396477,477242008440894,512426380529727,442056560644160,512428528144449,459649820430402,512430675628099,477242006474820,512426378563653,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,58794152012,63089119309,63089512526,63086891087,34536232497912903700561,204530908565586,178141553659987,239714206650452,239718501879893,459650896138326,486040249208919,521224621297752,459650894303321,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,56109797481,59867893867,64162861165,55570829423,408630210234900743977504880,208931102888049,208930563919986,477245766996083,490440443531380,543217001664629,477245765030006,490439906529399,543218612277368,490439904563321,208932176760954,204533591281787,208931637792892,490441517404285,486042931925118,490440978436223,481642737930368,427975384820241810414702721,230925093933186,244119770468483,230925091967108,244119231500421,543221297156230,512434432610439,525628572143752,244120844341385,239722260697226,239722258862219,244120305373324,525630184984717,521231599505550,525629646016655,31947657360,33021399185,31410196626,31409672339,31408623764,33021464725,31947067542,31946543255,31945494680,33020809369,33020285082,33019236507,26577834140,26576785565,3664450022650534889795930886302,66311590047,67385331872,65774129313,65773605026,65772556451,67385397412,66311000229,66310475942,66309427367,67384742056,67384217769,67383169194,60941766827,60940718252,56645750957,302267762492004626020765870,274910391472303,266113224183984,266113223659697,274909317206194,274909316681907,257312835670196,556418657849525,556418657325238,556418656276663,538822176313528,538822175264953,538817880297658,279308438048955,266113761120444,266113760596157,266113759547582,279307900653759,279307900129472,279307899080897,261711418069186,261707123101891,560817241297092,560817240772805,279309511921862,274910926442695,279308974526664,279308974002377,279308972953802,270508584964299,270504289997004,560818852565197,556420268658894,556420268134607,560818315170000,560818314645713,218839483159155665702949076,4107749085576597718,30507002302834934255472677865918679,379611858025047785011482841,3723878398533908715133967536347,35421856273850892062944,33945864616760112255203,33946116849130403926246,374793864665728548109258986,295012731564574974149791980,2416686261896018120986900336877,2505817944281789580023870296309,218841106616742743149580536,295005647204103767823323387,30506011840789485172599468301488385,311907879299243541086212355,23909610725211147211012,2416152838,4026765576,6174249225,10469216522,36780085516,38390698254,40538181904,44833149202,3490025748,4026896662,7248122136,11543089434,37853958428,38390829342,41612054816,45907022114,129756600832291,129757137703204,120959970414885,129756063437094,129756062912807,398071264547112,398071264022825,31289353326164871090474,33650536567599693697323,394124871286943072905269548,33945864629959086248237,191337842970926,200133935993135,186939257491760,472847183614257,481643276636466,468448598135091,472846644646196,481642737668405,226526510551350,235322603573559,222127925072184,508035851194681,516831944216890,503637265715515,516832481087804,516831405248829,2337514919485463383937099796800,2476167837747515523381427867970,2525699946428766109927489311043,110874169668,26714110299565811962182,37635807919851809476936,305892768649057683332469066,257527913381994995692802380,2268163679884252701806416826701,276870726549865660946780496,115708236113,3109892780192054758674024436073,20771693301654273454557253831692658,111947911539,110876397941,102819729782,114094936439,29856974723800339790458176694391160,461828554846805744978694522,473913975381508598435877243,494455678061052546466845053,158197117715687752731464747466059223424,1911609144309572047241520648577,102822875522,1911609144309409902263651832196,5709682305685905030576451060872606052309701000,291385511383846930658562442,295010370147117758516138380,19797493857452180194914308276294030,19797493857452180284986300823703953,33650536567599694778770,3268312835528038054057002471828,291386101679666085457367446,2535607094701117628934593089943,102823137689,3793203040733890052314861670810,85080896402689045516132031130746425758,84567364000,102284104098,116242747811,102286266788,113023685029,102284235174,110874038695,101210362280,112486945193,2476152119350389037211321176490,308311653576219430940381612,30550979072081988686255,113021522353,83493360050,83086161844304760700203810415336296885,478750269027835068952154550,304681923214942141158134200,484784271504135513069195706,3723878398533872666537954611643,267197991683150166724317629,102285480383,3070237586602510439716137669057,2535592580064181918814509732290,101211738564,309522350427382525748711877,3773396000105323967912179667398,37783490022612003590601,267197401387339808018534859,113022505420,27747218134252147839438,3783299521305122794240196153808,24501764877506079494713451443851731,2535534551182010452662828405204,105505984981,32616671994013257273814,3367337156862788469287586763223,1938474340153056681989179226570437772317144,470277161668759962972721625,67797605706495997883648211980384342493,3119739471842978618173023195616,3070244840157428127491185906145,1992894264339822927009259099388007521128936,233348806621753069284561386,233349544833789593105207788,28484961770008722477550,83086648552810605844948581005076337136,2535534551181848309879687385585,24015571433298488652639064568369650,302266581756288517379789299,3723877189608053071708579172853,102823268854,461828407236833154376339960,3763492480381354750471275680251,10304702164991478401066422056653308,111948763645,84411008364206417289128929221346529791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19885157301177822458377494172652234048265620264025597238622596117288203967439729337902948013639576196681251346015908869481439360068134809357610979731020350100277536254667847322340945001923980877254808831678837800497672383580925158662333880767915327180829075115643205095521229581133361589261878156976501257821952289505797214091634337372330365190137075442082743307967961632761595012395310177494933867543222584033261781479002225939964500333708971494773920261963943476556701472141326862073918239528164889930770801680117194650388292918772063900763735951124403066536297855349143518825071681142729185360576496642538308595044152107900965085904550497206797350047253773297095658667583748304544631649020365555151191818952079248230255009212683360495138269315982791553203863564516317358260558278694305780390921359418803365598748253131078135812621539048522029525644333266254539321148571966831217243116340224312228276286453199519481813493690383871593200541254213215829773360017088669420223788190450337162780739376115171760417793936476308473288385140337598188343037801886732959786512545695468539665814784123668346732364124182999695278387977020236047580137911670558520784658326456549588510773647186006503645703072495664922566146948741120037732691576370865385872364746860556078994079207878771497068601642122045168835547495337423992358893812379595529881533023768999336381235163886892399691011641783475679576540174748199064360803612834837521376444192052176743038910564523535226844527916604525496000346881063472044839206771607727018440933182044381151148492800427555114704566432443803911895985104533114575700225194852151193757794816647062609219988777506352200148905957456434044395245169740940168151994887135360563731900001477950450773747572095071434600534332676311498672079373731554375641996996701747561613752291837634374635472538263767894181764539503228638429194585375943086963090147539953627365673529426965921070930261489739122696194417746906970563820402611214058961624839327124084747423163916230788511661842880176895202166238965324986620646454945072508070426840379596998757788256904567510302531800536385693139417555814397616461262042435077512392518649563017262021167262052194473374730922646804175823206983753016719121630720274975234095324083903348842587028234525442473334397455696267294071489377357494445289379309205663655348342261301672767144537376413063273072864295663780260271950638864442734205703833772088605558689984446772719081495206674464719800159772292494937059007457751480593601088563127634568250380339159713761703593848660774139434347446605472661508862442351653022584951244150554227923763431985928784158424463518932098083559509619941992756052634414788821274670555242143601950822136579061277350159507663277027806333704787015082004284291951222831904241205191985735684465491735330903689701287058321022676132309241830100363232369863928879056033708773172316642613439613208052872468480369505568425628735871160739447475790191268900972295888545786598926851638929771465608548402004385003237310354709471866742639128928308717749522576957885283488025329980750018923381172004054060939393326123426611060256130305918055148237427004691256001193635013573844849990338674414154058538214480012196013368890716697481694881158289846505891064250742026974008013896267109828587840938308491364057958080339155247446772850804345927685817480322697444775598002666020087960617649874370614282478986617336706591094426900548540166793880195507618799314084669642140972847127190193144179734159300638967856672864714950891260212356532846165403263550200909711195639613524017008595644051586859341708149138522804402891632728393149585214586602329825722700244231752095835989845771417674961171918528224426740360618737029064172801589995159170169690719227222362512964568016543988882020908487205353535309174346226662556695881949116243711681020788291803346269083134174238101541645736019204171142628494559046741493033767971872358276951563863893294247326781155444442806327276056300413422701428203367038175463445231036640221926552747213749624246238873139820410942733935117042433153418575881235714854187222725760526572871477870728804566850254821971766431804188581837189612076515003526347112949891069828535187158406198068410477819772525796057825610085066874577598207159056238481032918117468080130)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10304702166201142054406405964435971,2535534551182082510257940075012,37783526058004213338630,19797493857452180357032899745354249,83493163531,111950074380,3793203041324257920268678074894,3783299521305122734857978090014,2416724951802412891149093212703,25151445801896717317554086385226272,2535592580064181927612213367329,3525797111177821447951515521570,2535534550886862543085429068323,114095002148,102820712998,102820975144,3080149578991026791500423828009,3723878399419406515654096589354,32616672055589132177966,281711300074929634634568242,34536232493505190302260,297430878405763610013012533,10304078169458791172989369094705720,114094805561,3367343204000643734258936058427,302266581756288516842918460,309522645611314291016176189,30992779768966474831232562157818431,555392668548685884668290331002590109766209,16815420743458435572145318164672261282710884937,75729922594317519256485578309858745209281148339661022053995093,24501695552863879513411458949485143,23203690671332491853376231406244441,101212263002,3654553756333927461526159757915,25151356598886822673028004585443932,3070237586602492414317411734110,24501695551654658545891650421953119,30506001937269466253650626960069217,85080896432399607344424866670119424611,696982703330798953933988280747377105998440,30551285336651353068141,30830530399284500837764638853993070,28558900509164714133691707377095279,70456386216624323759461067773664432755,30506011840789780536712606355067508,115170382453,461828554846790351815905911,3367340786149004507199608328824,4549820300882864086125389451255992195477541497,30992789678531565930422283925426811,3783298311641415349487571767932,30992789678531565930457468298039934,479948568225676996370371200,250273620792726850219020930,70452816175774495827795735522111001221,31289407204406810546822,479958604479581744309408392,400169500385016218778800777,70457359891139638563532955323616924300,110873776781,115168023182,4248716608564269051576838656655,4139826251733796487500073276049,696982703006230821012279327862065770959507,84566119060,30550834725971507253911,3080141115182015798610119889560,3080120554292272171703679980185,24015403004544226530929624579445403,3733781919438559667073520112288,25475914766627096899847914417197730,3733752895034952956850417570467,84567102117,30506011848043778176258150432543398,3109912123005168590539379774119,461828407164757958756635308,2535607095586705433272448357037,9233559411156403537133648481404614059291349693,24502240263406274219370601326875326,3733752895034952956850416652991,22717170333583424789525594194350784,3783299521304960605267365434050,250275686990227881483047622,25151445798269497118827035401425608,2416735828444972180940004954825,2535607095586705494845100036810,114097165003,31073919316944844212372974356173517,3733780710070000138491606799059,3729380746179875559,4594210436187886315,253228318989209752806616308309103350514,766340952224822492662614866483417765405563718595351325,2416716485631858346873209000734,1911609144309409902262846526284,170159196379609149421331482699291726670,227305210955793596409877327,83492639568,3723877189608053071699988222801,101209379666,20771415994622254417852181388890963,309515560800331379412079448,276871759909884336914338650,2050256010267545559614341387100,1127143484105361283242513704719834246779747,2535607091896960290760696959844,1911609144309427916661356008293,1393964742534457072851120908547490946257768,3723878398533908723922275439466,276874563851012335905969006,19797899906621212106205535578297200,3723878398533908688737902826354,25151356598886822673028008880935795,25151356598887265412911171535934324,116242879349,17282663238321195598732124329087862,19797682029174002731415949878793101,250275687062285475521106833,168164137213550407668173451476473779091,51428099080019926117315058259302833106988693016717933822776224,11419331931635783826757119091988236693505053628,2535601047267591968651026895810,421298987663523234753044957260873747517065585043715435670598489055,137589864722840012355620186077178663914,562771673480426666694788280735981083785791128880092147,2050253591235152467878991467510,2535534550886808506484554241015,170161305661058109675687298112450204666,2047308880134119364842496102141557978436606,25152238128261264979818252283450367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10746226382771004696184550350806159324975522660325452457052303990080835838895462673270611048303996440124375227006991586572874353147118040373774908653279632577856930320451844418916706567468606096259264049071046517059341690164626150534341899359696080873931915689796969280035094879837803141710043981987258746655563966610477919349474022441397831520894091085055614440757720611519652542526639151387199292986815285325575352417673939847714650006738483824264255038311328790977296980628919729068082830947299583661291505815853734893861436841759728045987680250271211698821561068620105375808370470605368288776539047967461275011016050287399747344388303052070219202057341548864122822504832087813320502423421616950136116411480231997079092900958727615416509583607561321649120386226382108554475096658675911011924302840137129953552821463902111671911413513612472575051733898124947350147359083143217055880326021210753396636062196367978314375445155005492019750524116536335591824567758025389810344335941192947291825653145018797081929724561766793175551692851519922124169710411373168910176717168392623520039455736574382347126660099926884344336637144117329020050909873179967902918847157318330648674051743776949956978612170340961646351142658706677369661580326043773616235850420468687024845383486488283521648448670181871039947944516322814042531432526427097951146843058843305352381838044971730705336116582805103617402729040822086718186253889789833048141419934551359394038966518477974851633329900918086268082689238911601989456310439149381897094841351183219315106799020787008744000078947919821650940110785342166455775254854303716471304244108557729657760109196853697121367391064206747412865289021985658698333063467557903480350014711897448103450835005562457673448584446097627648177695319784028042926092124563330183028333760202592131745257074658600815820445168583680123187330359132595948092419645516873382188454569816460510485679374129694098657170259975288287971541979085128060117946593974025031137041903833680683629407139035560727056416587832297418905998849357585328309841620884670468372595672507084241045865577179007893347794247573765427864098442110805829429643548861571625459352974846828120757982417019689636991667477274419515888013782690062069503245698626675426321129645649108726649922116300075732602723011270566115412561002767195894071546238925858108816949007128328859073858833611380777435480701122384413320720412073299155147076717264063306099415699414231965382978782495705183216652448390454619106139574255154061505223588758061221692273299560638104580216724390982347187813357604955054785555101042049494463365799195927512128854042108513401878289839187087818996529962206574763086675628989173307685541143471179386692624363424872824179630709642489900246762042697847583888855029300267127615034155707776624991539020431524830098689467297059736757320544761663743920144645644228386877041804465717615596977463064794745145044051322037058690458567900084454096569017519145907626746342210154687000421264433206579326231748359623407296428666402577453869290291283109940509368990937236178731875090911188064268929322683168949234962401683538562702532355688466168304694407481228044944258981214952839755162930547430948055297790066379223282799753111937646836102682152091135148384096851315217559748079095910532589029942)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30830530399284500837764638585558049,276871759909884334497731741,2416735831249039425124409578714,30551285345448515605824,233350430349688099058619728,30586745259800272914017127693325684,170161305661058109675687256321345361297,3733780710070000138483015849415,1524635161784654970203510116533766355359188,2050256010267545528831776298455,22717170333583424735482398665905624,3763492480676610742045980366297,3080101211478870072072065390042,309520579395772478605661661,3783299521305122734856098256351,28558900509164714133691705498047969,3783299521305122776637540636132,3783299521305122741453168023013,102283122151,3773388737842498116878146016744,680641837828544599656069614922436250605033,93547167085939742952069763158262970599489352340970,28558900509164714133691707108660715,2050247543801734959974629414381,3733773447659456241663342319086,24015403004544226548948421135439343,93547167085939743114348851863956166819944918259187,2327231053858832394296376547246333858824422692409292465581102281363882944294426111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 695501163799773573795230042635591942664041700295693992174477549877025380952723843285679512869069361486520702736953368861722607981997921440663398885493253645522698559773420073543856891117204420731768824982643804018518616922660700451710467886072945939511525378431652364347816986963293507178361955201529023970829914957714504865828376497096366429747189258749309875174579079535528442544999914758882420029649948913712363209279485818026433027018213535801399281814905219519660897051299605804966865759714250768504096973344780108111832086189377440920066948935057204087019517215681179553129378231861088663518102867372266302432733079351126405668412865934322661072639865842132536451106191533029326275130694301912882008341303118933072290874521681457257883384886941879280309712374126878641841819858914369091039636632072606704270439060204799283370506764532426760268227850784752772767499292581382730511796596865586592875377253455783268403515467866182589120621076536763708482542996235707398919049397101119641640568764593715442460918367129194115832635735719794033345758187732041868591692211045394299203938159950997503091456545134737743161460490623263854374572820077926418918403654154142279272943946251176434233307188152166572986075359194195837932328269218260006075199354780025196174382682258226123127547103922259166301934784741005062031646587317551029172636787078761200129904470189217636849655235065709511409426542485841855887985750564857280279548267812458653913349913095334748566025578225839300687774934697027500984765214225975436668966748590998638652014294772916060526944109120007065297279442330538975979459410590878790612975079468892774978530825578228475911513890585273264646064752900788635963237099738359404838166445232126657601174080394962452983284312403698048998608651756066809490202803348395269869408856622468008513129399447446892868025068024806349770814644441031447969965205117908285419819398207120651958611008472658190006977267236706889032686094307794124811567370894301080317265279628979835706565034189855555856578738483459473907673047833274904645408316382733884465098237267842306303639445952744509759352225174580321420890372471569311367328118579641481213107710870551602043545649622890253169510473426515392462146116434466630808982400935375038895486847352939812289604941509764833843940567200785189831183015739084693058235434913913396709849406111342144325135870341732667050994917781661202162874729167917602552114043366051657151161539109233020808658668757996121596118958170486213227725948330416942091377539229015955011397162985385485689486929452859840307356462727350822463291355061293653739731597651018860935252447427344760225442545668518446983211045770939282438702190596664199957605147194312634090640662797108022030280385199464987128336633817151833269633037655143933854865828222136975050355508919458789938077442385926356288337500904916207959408288899105715980622708393114844447076497209947059206007831399820)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780536692826153064026,249905248999747463862172501622948337244,30506011840789780536677421714019952,85080734083956028483959120700346537768,2773092081588683954088936249139,6277844113555606521965408416569288325166741521881100031919,375985080566203897487366064,6277844113555606521965408416569288325166741559265300682743,3451292826878314580862573036015729329143305788723311701664530094200831]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 342663209265337670317251465002743865041159439286500149060959859140173941177825686972408863130842584307431086757223525448337297664654848850362451196309649028584821292481310361110701841082504088549670990517947476545862064791237980842330963428156573884615442726518210310953736903079645034140574833795551378112114116893313536816725474057299834772975377367577648282211617904769349598618049019342035841985785115784683882035182554612695593102912516196153820756789708550470791764156172975210523091792569928212265720791904602939291551767772116232334195602846585156901293841775852324416327521874945884335431102215809095236772608563812088638443332548505674547618823308479290389640626167801270658717405856572399447128569248412979221184989676039652195234826663575157555042436583149540751638699976631290962796525588756698941021317458825878323977684422353290376460085847747084071590435126582849251930833461736441016875649250251358684285335422013086905945824919725672121522375544471333751677219686284207788135047702388281116712956877851547377817996665116029196336850144042294589949165598960842955631556182904698884859492248228262007440238196311632751030673845295921538216992349698680942963744029889351197207749581765014781150805349440074689913879530174039602410074789391219914425664184723316850008419815700557856747832653679125705443966609268011330796971655940776192448059843316167364537028898906275649622497295543175814023493694235885050252483267844784578343176408256031604648195137312322470314046405509735071960479775087949303032123202521647285468432505232995203086950921738786738967566855315779047101134084314177466027669498023509151540802297652923134217610937205972198475299808312227277921255073861378088994301042529979595655270069991527794037434766148769441862347324310640771875251757801766736911081721492826918097241453907361118848473484792035898783571502989075444748484853828581389432389039926155474471797523831374362758810752996184708953672940297122504698980909013516118381092408424874428232422186350409179572198451116438646793686588769217471453729070498504417998192454595017669389724293639374079366024745867529141048165423258916116733969806975277586151880221092876463359561945437575596574511573512104313941462780131412753635179250100713591257090211596262921046350727973851186337307452309622108850852508341267642525683139186780602340730027105985286278995132028981501482267228030922494684130793719687561684111348517091810027173814340730847899782785496032824904584272290935519038833498250639584690923907389294406540976816117513421318921861543969677850307709545654482358700591265303104383688044325254114995804521292554698116427020963044377402436545150907383942323221338529901694927926902961820002476147031908100945404599779157947133440619124792071821357821216647983992983608455637920028603971995978268951052)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3367345621852282965716307154992,11419331919670378778328828510530147778255755407,2535607095586705459660727425168,31289353326164871649426,2292419178002394448254877134422637060823192,3763604910925408868345191471257,22717170333585490824875045145942170,111947454619,113021065372,3763492480381408776077034002589,374776154674522877107837087,3070166259093691429063660083360,257528946742000473762338978,27747218134247849236643,27747218134218052376740,295010370093037178250172581,25232347580763326774385256212600998,2476177510334501825987165657255,3723878398533818651929728489642,22067737074572339454134351930071211,114094020780,113020541101,110873254062,295011402660312362194180271,109799774384,461828554846790343225612465,30506011840789780320504639868672178,29856974723799011120428926998321332,24015571418791378817272311907096758,24015403004543193405155310282774711,3723878399419406482655862364344,25151356598887265412911167240444089,3723878398533908730519345535162,309522645737434884140308667,3000909317625070300434263120060,3793181271361012626553895590077,116241766590,30506011840787714231125196656089279,295005647150034184015812800,67797605706496000835523644320311875780,3451281307944752429040748212689390757935870188755570836275311788529863,307104349844871064906373321,51428221700625149246229383474480158954358815925636034086148300,2535534550886718419098844043469,34831632655246777522383,2535573237251068064956504905937,111949289682,156867484428278604078075700368811661526,374784861591768861665695960,3070233959382329738058779629785,454574557099129818909022428,3624823851101936661010415196388,2535573241236033231813224601829,297428516934256594264889575,374784271350003903954098409,84416120145519756447639098199015987440,3466348180898822679940456749299,3723878399124258614864468777206,3783299521305122770042350180599,70456386216624325530816945786311743739,32470161148251430590717,454574999821002989960435968,36602447773617727248642,37192743583977506773252,37192743713720954689799,2179007819572186580172700784904,116241963273,2456363213788789816722162227467,2047290267047737860716869598558822331357455,277154422952952319776017004200585206036,250569863037254002317940862994978314517,114096773398,3733767409819642805337719970072,2228558062879159615250573433113,4169536812676645614097652259098,23909826915584906828060,4576057476125530398,33649779844097590303008,35420667275173707651362,36601258895891119216932,26861378024972473800998,23909718829193849739560,206045106545400232281616913878789953833,2270441056083287990353557031297974744521006,34684040540910610684208,33059484033738884520242,3793203041324257920268679125304,16772098722737419833344466591986353492928371001,4540129834176256315,696982703574187872805471228387572096932159,32321614270791040506177,523482737404368250154555719,3763492480381300700669818607944,256314707179050564649097545,307094019487900650284456267,1938407884107952335459909419278961501935951,463037037836432223131965776,1687928825440233789399876851799025475623251,37191554706249824999765,3793203037191682791817545259352,270826244341085788651362649,3773395996563116707419159271772,3763492480676610709047746140509,37486702611429177891167,470287197922664710911760737,459410703171527897864083811,30506011840789780320504635842140518,26861197825991664507240,696978715322154376894088127588318923495786,10385851581424081578169382155884911,680637185043761743939122031412482794527088,30506011840789780536690616122513777,253900722036519262069841353059519666548,33060384698677232179574,30507259758095331026126583596063095,85080734133505069652937873131429992827,276871759909884331276474750,2416724952245188739340851321216,374785156793719442012576130,3783299521305122770040470346115,468280382616925646485327670351186534472069,6277844123421857698325868199904900536098244704195785365894,6277862087469456034808280096642398607448350635374348704135,51428099077027502005561767769269299587581265475200524929046920,51428246220555630557409712802279044907337362449547990597998985,51428099077038464606049796989115266178432154056549462188071306,6277865080625879626251707074845706681242443789773592959371,6277844121960177633255305553776021755979805622013565704588,51428099077032982859730993364705388133877858642516011900574093,6277844119768326688687803700541065193464906985339665357198,51428099080029427483752925539981115526582220342056599066352015,51428099029137016353502740945570954989134103487114927360809360,421299992171530200994152585460433585815947598512167605255210277269,51428099080029426814616231385544697602376128832384948993104280,253900693057175954452617625,3763492480381408751883483224475,32174472690159508330908,34535655966782998518173,33945288098829181196702,26861594246142497986975,27451890065298370402720,34535655962384952007073,31584104822205959608738,29517817271173190392227,24795162540335207422372,29517529023204852636069,29517817253581004347814,30108185121534821669287,31584104822205691009448,33945288085635041663401,31436639013189729229226,51428221709609730204800292307000352536189920758582532468742571,406215605132538870822869420,360275537912893099765471661,340930363327552033328273838,442485446296811935570008495,442483380261475680100227504,336094069753274360757033393,324003336069812544786799026,442485446314837330271345075,355439244338615427194231220,2505817944724565500779637283253,411052636774753270960888246,1257898213499540007081870236087,3070244848864345375677988149688,1257898213499503969488221247929,1257819624170995367112986007994,3723878398533872686328894495163,3723878398533908730530352503228,3109856503562975099229216086461,30911660032861337989466484223646142,35049271596843900279592537636477375,236630168396478300677392952305434892736,67796956609947007405797159546214554049,454574852247050402700892611,493256788495342665231178180,4119990192014934616617689291205,493257378863210619048630726,4278468282136083506145896503751,4090253029095270880087980480969,4090296556919147956344774662603,4209121874843481996410426235341,4209143638755366494641562393039,115167762896,115168221649,4248735956100614165207198210515,4248752881947676631531862563285,4248757717651027156438692469207,4129886453165805148516367047129,4129915477421837873158001596891,113023031772,105504938461,475112864947218479671548383,475123491568991181428038113,475121130313705348586346979,106578549220,479956833592163865285171686,479959195063670864927070696,107652291049,107654650346,108725639659,489619974782594029768022509,109799381486,109799250415,6277844123421857698325868199904900536098244704200348768752,6277844123421857698325868199904900536098244704198201285105,6277844123421857698325868199904900536098244704194443188722,6277844123421857698325868199904900536098334778392456305139,6277844123421857698325868199904900536098244704174577392116,6277844123421857698325868199904900536098244704196590672373,6277844123421857698325868199904900536098244704197127543286,6277844123421857698325868199904900536098478893580532161015,6277844123421857698325868199904900536098244704174577261048,6277844123421857698325868199904900536098244704179947674105,6277844123421857698325868199904900536098244704174578801146,6277844123421857698325868199904900536098244704174578014715,51428099059071858264685512293620945191719181818069488439335420,51428099059075512643259598129584275890780749683041535042361853,51428099059071858621557328489921288980270339703712052844272126,51428246220553802966597645356012239371352718246101653418514943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1721609105721070678317154506356147313557447143922309290646168700093266288276751109648822241442038580041538616373335111865317133550550414781153118265613144031455840569265654266296157300538297603440891262875103127991519290324504745251275235647275964699910069121715858062560119009810218479108474250314774649471026676044504493713882285865937410555046236311215535041523264996764734809598914387355091474845417317944725955525443040222418755420881256260185489799241130965928578539642936196749595283697392145681446811068419364802203304894970879393961004276503861268115230800473597167533536528377400307623380018499094343300432805610535111587152951770965166816135736616963874283712675055124984559274393486935859351311788422623608334253703248861947498179870909008243734556691942273309500066077875207609778454626968403372677558405939194419781051687531140025700277340475700801402868970495467985524744877265458515258895625948489975936926247875635190993672461854481388874103431369879671202777385247363560276812654587082904375635497620471703934087469567167082425006816868533545362604558318902759021652733541759661306727703013677718818491202658202118629018385905388455823878305068151447567018065722482173230032030437467574933825812282906761248633395291301050074089223593072250377747655015253548382511676985173863423597994855112876620729569679067096368020579493983690035571660909241222793251642551150840699664896615429860650755421991021877766991563445195677741548218156787693761710099207863616959904810794848842149969523748415534779405670444127394322586753536293323795296548563890690450551734946462833263740217532618929115222251717075993318332706286179781501677014172381786752873675390655934267381950490660406350422434535396114483165002374639392775721868819758576355842714551951096389209028735681363811456961729332000079679452460890010456184297474661287266094480045131835324667782268310319781438677287742593737790989300813795258326230337273285143958285501454027819945999503521883954471655485444803244684679130919642756172504348814251087761661836440341793415840332565023356837231912996600191357610955750171828778430644475711752563757031698827216711274889471665579367476399586378492376414533155881545731067121868378563201522813631197095385748183796641883957579770036892393216761662465837986828853875939479632384632098622467530008030119286796243483243580726315474596107527292403072087015642264828553552239053308561449882981391263411813727855432261969016276010878146639419773429402163624735356194010859227348175096908859139028632004550495525683347530607478130634027302245392278529698299726043034876743022506428642901251549899407161878369123577683299859998273344239302001751784676877016063015507660877840199500221213859009043856826804750370931773034264486156714703918651524346309411859203636880845311693076371822177375866273218249757563983736976312937841128466750109425876389651164475172015816139453101392488454182311162535932837540777498113154145630339338117021153274396436472012607391100233972009048943262377346219087726174667811003748003049707780457110783909971679816033353157074399460416363363086726379401917091411307222777557030502299133183961828712485956689626152344552016885322253058182280037820226145691010127102340033993105289683947154696226302496696469165042783956537371774964873110537536706936435619975845088268848992841861507203439296163992970254980860975789752557064944020827858175887662427695869529647754342417846324496160588258266002749642774850821356953132842128198875527839729220867341488369177457681481685855439029593352056171878902244320048317385109350242632878100213284480860463691377195783208567168053058230056863522475895884705494604978439820906975127413599938938076576379257251881828780)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51428099059074051141622267226666072205948033400021878036077057,51428099077036637015237729542848460642447509853103121250490882,6277844123421857698325868199904900536098244704190953527811,51428099059071858264685512293620945191718886670164309086444036,30255578934535570725381,34682797512225863113222,4863988760683452937,93547167009713169529491192932355466173995175221772,93547167009713169529491192929994264889574540810767,32470161148247404026387,421299389569775583803593944462431530776690772895040678041353034263,1257898213499720155471990954521,3723869934872273547237672065563,51428098936341526716117552789055152250702621525627303640898079,24795342688717003561508,6277844121960177633255305553776021755979967753805348313640,295012731618624756815862313,3723878398533530386369204689450,3070237586602510439716138195499,51428098993213305394209070301632029056564234029496659745806893,302264220284781501363100206,421299992171521224086969618570040680701580806298180443444675975727,30506962616218127946426125511301681,2416735833167861145145346497076,253900692949087332160215605,220051213280179667255106103,3763492480381300689674971224632,28272896454929924018867128206267676319637800586560140280907520652308126265,3773396000105323926129932507706,51428099080030888985412034514382259273076592599951891654089276,249913038346299138246847887147439757887,295011698492852656843921985,460619628919076135833967170,34683139858365310704196,302267467019820483630144070,26861594155954623846984,4090307441384189657662554577485,279812878904908069674180437794372590161,696978715322273227600782983254887592303187,27156778182317086841429,208703562655783283247874723706804443737,30507259808878185001849201125792348,63810651965122397204138449283530168930,1049896470536797712518548265574,9220421119245622115292469123142331844787810728984415115885,51428098936341526716117552788892892973873408162235725630544494,6277844108440127772963568455744738705807958680684341893744,162184964348604984166547556927038167665,3723878398533314149815147076210,26714110365535969745524,162184964348604980624268238839980661371,2060145019929785945975989377660,295012731564508993519983229,2179001772729533281170834889342,411048357058066173695498880,218840368692951995351571074,2535573240645593299669373328004,2535592586705838537851002165894,27585226001110549700297291700279953,2535592580064181927611676498578,2535573237251068093547833760404,2535573237251068093545686014613,2047364697973484414159784232609026472024727,2179022326682310212490449525400,25151386309447765522154606459919001,2387036148572477422148150041243,85080896402689045958799755536240188061,10170294133399294109311005329425288599973436065,2535609509748563515426315704996,25151356591633120091309052928170661,24015403004543045831202720606362278,3723878398533656513547049147047,28484961778804815501993,2387020430027524740010880539306,291384330143556117121473196,24015571418791378763220315990956721,2535534551182082510253644618418,10304702164988674459872449950358195,2416745504574418062178744146612,20771574454571847336582542303074997,304682365432396758633716406,1393956765381442145305264538322552485976760,307092543226093552830651067,309520579431856246640515772,2228549599660048146741313804989,3763492480381300674281539541696,29856974723800044570495395517995713,309520579431788082558933698,2387020430027524740010880670403,680636517184281176642360187802761217317573,299849025048558531348536007,6277844119768326705021357312746111439706888142064539507400,37783490024808610929355,10304672454428764718536550725425868,299847992103104139846982349,421300193161427291774531092881470760942405280181657609862823910094,309522350535433726526888655,2337458098201018016701543389905,307100218566825491315858135,3109858921414632362678089489112,357857391305911442713320154,309522645611320897482627807,421298987393857905127132022070886884019132659929590875129028385507,295011108088942715088804580,85080896432399607344587011642351164135,275661947511497510402857704,2535609509748491449034037271273,22068380863841420033864592078936810,309522645611320900167080683,37045314008291889781485,295012731672674566862412526,295010370201160965587344112,276877220776704463463422707,3763604910925408868345193044724,2387033729982698209565729757941,34831632655242214120183,29518339723916216670971,2535592586705766480249178594044,696981374102832883206426034821534257519357,696981374102832883207163850541287111138047,309522645683378491520424704,3109856503562993133419739552513,3783299521305176813237878627074,28272990837788961317697437625647547217026197006642852333155222555815516934,27156489905753658497801,231612340943167171114577376112268838411756096090114529468477169820167864949516,14929656121781454110424799922887439,309522645683378489909811985,67797605706495997293460516603259198227,37192905966481298561813,51428099029137016175080445803713764810602115324771310438816534,33101942368427631102561061720890135,2694010198065413158121932856088,2535573237251032055952574290713,6277862087469456034810273938636075981257706345964769221403,421300193038749816235563948755965544474675901495957610038088801053,421300193038785735926680023356158353782684531520821292081306508063,2228553227175538874366101297953,51428099080030888985412034514382259273076592599951868031605539,276876482852898333780482852,2535592586705766442870347635493,3836152894397205858900489783390719197829012262,2535573237251068093547833891623,309518217906306064357268265,461828554846816746537982763,2357324384901914691888170343213,2228539928991865430999741111086,304684728399169200084917042,3109856503120091105275994413875,421298987663616030242771485536139393384932014098247375735542881077,2535573237251032055952574421814,2535573237251068093545686407991,233349544545658172999473976,2535534550886862549679277382457,9367738265731277411833979673708073549715410738048250157883,2535534550886718419098038737724,35421784130496021437246,34481304692310739782954165007096640,30506001937269466199600823354563393,29856964820279730287453196325002051,62276107467147748232643990811998510291053158996045869745511242,28883300220580402643788181124979531,305895130084535885419649869,220049884916230249637976911,37783489989615648611153,10304702164990592849198520632843095,454574999820996384031808345,3892234614885201898028365323099,461828407020607583086943068,168167626293139806569753700024512584541,168167626213903181131345639724951935839,2080011867345974132072969990744461946952545,10142373488557809100456557798529891,85080734083981415483268999769270229861,3763488853161210035830299433831,3119751561396466806824578521961,555407955725550533873889756378362844355435,3070244848864273304883368336236,10304672454430092956116870290119533,2535592580064145890017490770798,10323273131373531958878941419881065943535282471914682129269,51428099047101795059355459829599417170490958703925276792691574,73112570400034631188710815706995170168,3451281304730483973769799606700823618062400559556018154448718472780665,222466703393909317098969979,9817280530721006149050888811748222,74445774203715787254945616538280205183,25475914804104092455817591959493506,2387033729982806295956517428100,2535609505025620494827547696005,85080896432399606900892277393736375174,421300393955114055067206701196377627382694414118132105167725501320,696982703330798934589699265315005591985033,374785156793719442013100939,6277865081722050477518352807684815038872176226851586251660,3070240004454149668973682400141,257528946742000473762339727,421299992171527213686233156011493643564554791738257802491758222224,696978714916545803743622939935099366972306,10142413177601617588666006243122070,93547479203727314449488581177599095229110697794460,28484673513235432610717,30506011840789780536712614946053022,36602664199304428952481,28272896471392402735013552559500388216775536255072497785404905338179525538,276872497851704879334333350,85080896402679367025142574303210150823,454574557099165003281636267,24339485793635942417332290862619565,22716853402798152146275088674102190,309522645521213711166446511,309522350427382521722149808,305885979526585640750291889,295005647150023188899535795,44214974365894249751705042562472903095274088569782,2535609513438380717724418382775,411063852395152285389953976,3070244839271966386558696987577,3451281305533781314488696812818696446957074782559530760667352428026811,421299992171530205014397152604262048232504653587029165004543105981,421300193161418308289832521771576156441989382966916868428676307903,29856974740725743968868964479966145,2248773312146818621128288048869790425095115,5709671412662073875523514545575574218505493454,302267762492004611255802831,35049241881443712377145271124761552,615300976753017211059428764651775691267026,30992779768966032055331598674664403,275659882034625200912079829,26714002272539253152727,17363565088512509717354553282829273,3070166259093691409269766527962,30830500685096632955841576960924635,295005647204103770776640476,421298987099522969712486034313370896637803886797197831924566825950,74445774203715786664649797383481400288,2505882018383210803498817297377,24014927624686742370886763183381475,357850307612056555664677861,227304768017763046341254119,3723878398533872664338930375657,67797524626382444011397843746247810027,1393958760278230075301446400603344334887917,3070196483124643542324197759983,3424321360875131545614013866597820726324561721744108554916759197752319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 35063306065764407304000821467120901212297809275188132708909959326228772367576480277433610499179663890652562597013434735963233680377423753411780677505369136069123907754211305252120196888185687246935566820831673635609092647492851222932453453571094314942430299996139493360180350680961273813940544306431875369473352606001792656315776094514929814275328030861761676409241449973144835075959260817847265672745581812148460731813488087329884412476695465652043090381916595852981836657692020955328687161548630968208592926592422102357170858863547474260413374703600336620569079871163490408226841106198104790287044846477019952660699569929723821455221981996324038745558179419190541663042350839988963607415496126607442965855926715863945398595559816675956837975405055109356757642451710210104661536799028030858229715208611065076731914495776656457992724028347098466475908824668015389650292359054664303760953390869344517387404638748872279517346471513244994838187726145826450112873067795384419247190869089691532743786097006468195353839875502431487892158767172588494049851834642159841264354536592988107758956171926132344323585482627034047775296816576975746578802128242565511586464057737935297850179678342285111589178758834115134886482749428581605443602531366017668602849289620593465773098229017356963801957060604205162085911855329323558655980854044933144607751124069167318219176781834736778098463497523426079308719363168727346975884917375968567734660247035333388373878255897384838563715305641174723318018186217612264606071939125653505387121190269067740301717363556165262304530750376358374873078816171244660340526818260952891244485093347244034077455132874617714500608014316076173489679615197882808767749962303526425959920161379664702466731048358324633293192364447167764212922315795189349526943082450876438632245164425739723048454290864529557678889645228378639332806168526063809545599315215423134491981201883188625739648926710323532431140552146213148426485940058131973480943606278896049110968779806343457353244065763493638823217789067600487621754994166125195018528547490902763162827686734618197501669243465168413114971797188678073303653307009308814737293607437155139638095071577624104430100671072621332996615507849792618816446155886491034637947399911636365769048253866376738378713274446569855167846885730665722204338773496873269734208231551531113493438903742089802400289721878213247480932081984750031690793912403908725120580436211550757645143543041547712459544898699538534142976540318915522200391873479091576315463637197539607728453573412718614949735090289523943358543049039992960736970251013271029786413766568321015304274308093354388409239482796836155372864445050822154355310837714190072984983182174943454291015293753255459458342688124474960540987287436131160757076154865788138833540600129962791129087724376895346821781188931515738441906648832118312071916238345985740971821290418522702814081114604346123965448958449481421265369069628823366804516376294002872436575267216874809958930295579014079222334260936512098789589243359918001078287477313175530793129905685380327035959045204223303356588042634732374666778880418041579024611688200121750434083674494250842035222215506689638188850935301241346517954913164890546788962922106427322345567986126507871593032324824407217473649087751963599905164000933774278587266698010062496763590690724999475027909506169021540442581786457630317734722944997714612985262034465752380432358736940525571026701852498885571659774881551107241772771175854929286726101318286111309483247906631174180975042137651660600653175453432247760235039547877904871276540667964782839963801258286851704160493556676229688858422741402249829240967150013582925786705241310110870343441620270900817636005752647881857904701177163177183902860727485239620112564694688415208469588944250687144123104311078046268889374424202520723510341662504828481503602299568002020134083045467543614717206387910170)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533818623342425709576,10142403270453787094221273487940634,696981374021653723560518189300762537139228,421298987663619023397767927302139384561204846438952972839353687094,6277862087468920680793288061399516386208439181429169822783,30507259758094297918360070739729472,478752777568851908727479363,34388009943404070902852,3723878398533602450560311925829,1260165177169609706096111527340017896493736958324055111,3644650234838800546445638769737,58491062406781639478676247560183127116,28272923437921690643135999800309147640693483668472944836966442261683215443,243021246520722781740604501,3109856503120181183866148920409,4159633292952730481638819896410,196735561181581219042491285537764318302,253907698650631610280138872415893888097,6277844108440127772963568455675401974349781276381639220325,455782891505949016371010673,6277844121593865527285374304420363676869606721187860585592,33797822254624552361082,276871759909884328860097659,276871759909884331276016764,6277844121593865527285374466689554907172351544396665461887,295005647150023189973277831,421299791304283645894175447786347109304724168114380336323351682202,34387757706632512019611,22717170368644487329768272528841890,362693684952237913229597860,227305210955804590183980199,227305210955804592599899304,2495963990959236518527910157484,9817557829289806056218067437395118,22717170333583424771511195684871344,247857539806734889492552883,10323243193606833109676427832760061685030465207014581935285,555392667169343382335576779598782557101239,3882326258719940343936451812537,227305210955813386277002426,227305210955813388692921531,78432889818080562102233055728447397053,37635663597914204380351,307104349556640688754138305,307104350637504599325023427,307104349916928658944433348,26861720371111921392837,3549205980934085830,35421856282648058961095,6277844108440127772963568455576361935356026385696007494858,51428270740485015207046157866481092422356680970403994184555724,37783526058003408854221,37340443892473248226510,51428221700626245729296527417512457059631915468869091655556303,31436639006588096060626,51428098936341526716117552788081556974435534989948348287261907,421298987786224661748138209542853095632097962722239335947183168724,442483380261466868974722261,2535592580064145857028920483031,459410703171512495842434264,276876482798848542256012505,454574999820961199659195610,2535607091896852204378498440411,2535573237251032031761439431901,291384329711228145885453536,308311652801468337530281186,411053227052551430178741477,2931588307957733810748174933222,3367328694677325181649181908199,4209143639198070324804252409064,51428246220554899405041520830500351131892725305193369106750697,3525793483957514632296224038122,3723877189607999037300553325803,2971128636475674098945734384876,3783298311641415384663353433325,3723878398533908750318340185326,3723874771756359772857562864879,3763488853161210071018967538928,4090256657200985375872209493235,10304672454429650288379272804375796,10304702164988674459868046803377397,8600633083084024112648552952438006,206045999199247288744255341686135168247,20528274684314353165447461222391032,19797969280835568923860868998012153,10385792168770284481460194453003515,10304702164991478743359784409111805,10304672454430092956103678298135806,3451292826878388182562940055704785686095811413612534292027165795785985,9087618921352024811390322480585986,10142403264400598490692155161222404,85080896363065285472934564519535353093,85080896432395979681468187071650700550,85080409565416877166995646704291880199,83086648750910034172654521025814076680,253907698650631607918955630976775789833,28272990837788961317697433606518033666677877952230591259360107016449006858,57163132643667681455728475384666266891,80427462463830570631743914838069910796,83085512351595613066579389929799949581,225987908146235002309253588375153843470,252580904514281318110729845164036496655,2052663664323876836022251746954880496639248,555392668548685893131951695983097139043601,1023691663359497750948041213714282748484882,128617809089700860333219428829049656055407378111767,9244375313765968602896380110397918853172734368122965007640,2476152119350389041610709867801,2337514925536680037839022497052,249913362567718171992340805548128902429,2535607095586705494857716997406,696982703249590076470336095555632694631718,3109858921414614328486222699815,10304078168249422613473980783992106,461847149182795861154798893,146890079366030557442249367263327886638,162184314905402554967696391214505008433,3070244840157428127491186433330,307104350925728376260304180,220049293773888312896593206,3783299521305050677263940295991,249914336579042638434544783683321863480,6277859095411343970139999845391740232976927716173902880058,212796772756690750714387771,430393531643407235837730109,19797890041790804217986280237178176,421298987589921542789570468988043081309216194378990146783889169729,299839283726515937513872708,421298987541004415813410593480080379845310215621640943635921739078,51428099059071857774041894007041036733371892524408959177432392,2337464144601003531920529038665,5709649635919088655512741982900857830319365451,374785747035486605189782861,10385851610443466391306522017340753,295010370147117765495496018,461828554846755158048349524,231611567893646563205231004609226569810029212459456732729845425376324965211479,2416716486369800167415628995928,51428098996206460747462759478113274634006175534780868187266394,10385851611655196043942966307626331,3783299521305050719057461845341,1842265156787323341012868406622,2505823989943959364494886542688,3783298310312817347042902777186,285340734711847580704873827,36602663981590121454949,10142324031407546594694035724639592,28272896464806968977639193634978283921350940179267643239729992180153818475,18600019414466515304392238051637771992798141806,309522645611292308568743279,2535609505025620475032310947185,309522350535400734466940276,3763488851832612105955277446518,227304768017760847317998967,379621450331966117467987320,10304702164988674333771660383985017,2505885649293406934004113481082,18199259295180862886298241711057086235334221181,696978715322243524299593896481140519771520,309522350283243135798517121,305885979580635433348996482,270826097595949486737202564,2387033729982698209564119113093,2387033729982662160974011211142,309522645737434879845342599,37488252056408373108108,307102579966246305322245518,696978715322273227605948756215245447372177,275666375576769522827926931,2387033729982662174168150744469,28272923437921088114929189005135641378166295200494407605890459508892605850,28558900518836120726630953609338267,249913038346299138246847882733287087516,290175847388020042164215198,24502408684908899884795727566806431,2179039251643496560531780017568,6277859094314593413833067601786275670365974518738659941793,3080120554292272171703679065506,150905753736704127701821282953430936052896224910763,291385954105731089848114606,3773394791769709966293831425460,2535592584787088904016773520821,84416120086088964778120943507185507767,20771415959560454602356895763045816,473913974660849086315437498,421299992171521225183095895568878705969483169561336178348631367100,494463942418609938515959229,33650122190237037895103,151549273994547008884366609687503838659,10385851605610567035968202602880453,162184314905402554967714407813378874826,696982703330798950301011905231397888138700,304684285785520993186749901,25151445730569651220407800007073230,299847992103141523242327503,309522350085040771729628625,51428221709609730873882541282729420306243495662577766929112531,421299992171551156736806729528551115431326766244719227201262558681,421299992171557143046085961990279211644014440866451670176314007014,162184314954924992242498158100454055401,51428221700629899438652248007746056248846660621835440127581680,1328613908110745536450543974410212369800692,3080149578991026780494838078965,682497155566198007923855751484946255878379035887443450,9220175683795569279993511177337171884801249174891465022973,154868611426354835881235007183481544191]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 97972950846299109793874910687149111221704110797695719914873616011279358014985549388818114195336551028131443837893154202927149807355237415460990425043404074181513722090721978749711109711872819529735663042459729956432985605978934383956772103362045677478028824896442844144927334567042697347677883496317484448640991084106338046889368111047930576818481599369625013144022839276390462123136036902320663057705591470029634679232235605812316595490707461588485125988751625561607481665739557925905696635095473247736237064725748017347362631381668157729822965822101707351508874124880683322294995865202469427710080886908310651496695227794801070523964183488667780100121258160595883105786628031389568863107491384227056017444163954116260713156707190576420617159370789069121385129527193628335858783668113854975987255005699949903303837731838216792229069816044410233721639081980051655206751708291528006883850106884283657316273340040387398848218422220059397680159718160997877542969295410964451419497681878304358120264166699888617022599500005435501759749514039092889007919635781098864766037422736093760886170109821002702451996370267114259791225748839642752890299746471708310842053680539224089302935363865782087678708616045840128483491112497623610044809284945445687713837157521638794353521825216081129163604275362845426735728312317560077208811689031058851457128627115652386751150410475731390930987992060973471103869783287954246598059819751537441180499965923743414244742876698589377588219513592556965331095630164267680048270138318106045603293726226550992894400272006781107102104499820962033674413583690897038003445814650059874534700183748758316250581605607805146276012862252099167604874664976026940733190532204567926792727219632634938839908572591261745994508163653402333753939198145106590061296182259573672068894959067511426948421235799427273384954629719994691337031478012349566267451401585607969480761157418776531304737441548401602438677062133167517167773845132679010582131691396184441756502926010606134707964959114735864942441903412384511305868818960068125971772542003337150806868299557985536249723052630491056925337949287205601116801156809102869214109254276940441927336875586734247929454033326075637974473904415756414100287841776544987562928076494925799422204791429115894001384273308579549989096349050197200855561026536266083089984315765764998261325013586450619971143632201082591934023336078757570805746506704369748268830716860121740216983898561974808550224332108105905396613213085302337596859458139167140695915118452049491327034770396300101378656663852908538118944260419903676823918058551619186724070761039722754365613318569951137863120857786834353250360016764574647755786355255819650050669586749754318813518168457933328278161521331535084164595153147016134066133649700448306594845207302428651353559611291835692663352698566318138088678441040164740425497135096540843759293290906709833062803424575463947628271664717405142543090526281889706614835432421402503645270317673223990836580194294876301298321926193090490935504131869123552445236587270974402918817179196646108000950911237231533964049041393509718910610153077096063145997175750258928156974659096680744641380809245399391846880250755538794587199277101172490657697733933379046710525924838681151264939534696600116971288353179771651477532730666320523487032741958238948513622187549636295346600321510343851724943544983636888774176877066496927574558187226609699498043686527427170335567097426802571512296222591130684118809738875347755663901518508238010017625035254618925291484862061699199723558742699331291344455230736204942667769586683841164070600905834185570680915011505166228209438441805919695542443096796727683178557996264405912321527293)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30587141486457203185341765692726809,6277859094314325652440861621439791199895712295597434052200,2535573237251068093547028455017,257529684737870812538510954,84415876746676813796792579657793773163,276871759909884336914472559,6277844108440127772963568455576361935355900247516333317744,83492839025,233350430349677100989062770,2535607095586705494845100039795,4090267537976101792898070552180,6277844108440127772963568455576361935355954321498187341435,51428221700625149246180382813643543815620089982165849530015356,6277859094312764573053045571620554855935891955931953864411,766338394239867557366376627133849874773177848079687458,51428221700610167382450550652024790018021489091224445768802085,455791894742051485955497792,6277859095411344062696803647887002295014820937592843116384,766340586849135476897243902925670441560081116074188724,85080734133479678078673314406352658372,227304768089831635495460805,3451281306939239045129282635278282711491708718158511742456962295898111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1003770500670737453721111370407200922034252325392724310911080546195772834361814704002758010674497456563430996162930474570189912951409941613339636739202496704964706070769569621216121301465441622880851022824771610314968080833358845546143704799272728382998255128305712304540718940992938668380597054827995913717986239945063036543179371049787174335606226145658235425006115487198680682177802409715128417835418194965942266256171357065172926720215391992064330233943250418135222847789737639091185984257308032048218298425858602725133664653402016005428899474544787298642527725043836584627579480156222794574975776596379917678441530342230964767698639760053989448470279512364476423873160542391864480672992333151895116788033564871216699751564817757475363061200950168550575713489011658146589374810556677839426866625066408882645131594471128528812931915295366984677163874990645923043358727354907953564225813074128457209701944407926300584634044250328149204384324607397573059558384617536596138200695641751084695101107158258272235642533902323070126459954571509332301093191062311658006917502325383095907345187840547354357733999886448030529580207177372393524557982638908818108257187895459448161786418740095297208782150893966314297673278192663864374331847034368719738318810048644568577019799351512076109328206709936325266640282844512578946852326423310797844280885256994811987484668629125224864127015304506731026617500904915477551100742682610000867173455908868438973460197691812805824660841460847433621857226006372288067099973620562197040605856462545142795604767678817118688381472471514620813428285946165235650749593404493442407154906636788548260421796252015517877778314518622764634498258661554899963088291163994839369404947788009819210204692197538420130775849223214895541036244044870198746850197926473681511280477577561618919822203432263007571274920196858404632966128726194032204306768459205651829595342062237850081577622306837293601050849270966369963870071985378950428754907426253789742502203090783851077914942160870857283817532542625252475277596335262177260830532464401446903830829313165548547924363547858303831912255447396905073382693217620564771208626271975897773946017095665567326550431294437393009687680808538277981333913399497094468796856688144711460222859900530768255468685559401991908718951384177590441468835533753328275160755492341832392926031569180225037371848629874231417191678136210174129617562741338985878855342344134336671392447795667214403677519862764896243410877219877549613493976294337566929256302816572435700241095645942364285679556744337705651129326659825179907394388303202672334292413971229028158345932193983212053312621101686816759079263089743885981914320428337650816754290926082340292741142047481650573430074467925736060989169299187222673563390936329264154146134601640125993870121062309706365541830030320397393454716255129717838819844599189340985973502561466277508866291090594036145265307757462212)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3763492480380958365525756190779,305895130102515090966093885,4278471909355921905637561999423,309522350535444721643167808,309522350535468915193946177,37783490024800017883202,421300393955114056163868010963049388048026395034710528801665556550,20771574454571847300544948117348432,309522350283243142510420072,459410260377623521054335181,309522350427345129734840540,139590177919436654624849254991234444822585609560344,10142403199118751949583155377512729,76740610311775209225770364081886170601430213737395414565134618,696982703574227486886433140666165929943330,7871896530648098719803578970134944235065400637378970178094392213928551031697598404282854392489450998878904656,212796772756637965832397137,421299992171542180558813442022773809226023930810092225715800252755,309522350283199155333407060,51428098936341526716117552788081556974435977801893503563571542,2525699946428766116524559081816,28272923437921088114956130327433263726405899283103911014709078151569187161,2387020430027470696815352226138,291384329783294536016404828,231611567206080701406836335905310052247992920296896631136373811639629589389662,31073909396492041102154636983476575,85080896392761338715454327031082393953,2693850619857224027070871642467,2179039251643928925887216886116,1792746345847420716211414245734,220051213172135061398167913,3070244840157428127488770417003,307093872184388361979371885,10480729480754729093388766556467546690564255448882528588483506138261938363820443270520393691799923,6277859095411343910246980035018216253163830494810628530548,17850679645947489401656219202363767,33059844266730003112312,29856974723799454220641849069543803,3723878398533872686337485447550,3070237586159788581946303750527,28272896387461023120951701160316168500594561515639383096024957967751324032,7601540085918316944759636296580810372331460348137475088771,10304583310648117730904779124875653,3109815400085126236027799544198,285341177433676756256203143,374793864827864733374980489,45749042318667342389643,24015403058946036005546125238116750,24015403058946036131662312263229839,3783299521305122741461758976401,85080896402679366139698865363563618706,1143431753061891645018202707665286334998234207888679320,19148912316906225125729595191337371,34805823222997214465552374582714781,295010370147117773816504735,4209143639198070324807473799584,305892768649057673128714657,51428221700625880576758530407088473813985753107387685380399524,3723878398533530359980925165989,3525783811222792113366019252649,28883349732136901950712539292803498,1109328481019049873395005071787,1257893375287558382342231794093,305892768721132859352687023,309522645683396053100896689,30505942506474107692912768907485618,696978715322243524299593896481138640724403,421299992171527213686054750049905398579422506434960602955324957109,3451289535869150934517623262915110964701928108764892783113997073097143,421299992171539186307467764806611323165572115568838146189724328376,3783299521305104727055732285882,128624633983424574551147841604515216811064440693185,1257893376614985299336512184776,84415876667443809528177269028865483209,3451289535869101867720455739850087977941051575500144501150777912173002,309522350283265126031860173,28272896387461023120951701160316168497938296341253248071812931576219705806,1536052455961837763152632574277123968917986523376081850792364472672858817889503906975979872719,78947109268331337413771851354715149595533930752826664191926736,78143640246201842276000870308544568294272829255935267774276049,80554047312590327689313813447056312198056133746609457027228114,81357516334719822827084794493226893499317235243500853444878803,81960118101316944180413030277854829475269998350879392268132820,79549711034928458767100087139343085571486693860205203015180757,82160985356849317964855775539397474800578336740392249862529494,79750578290460832551542832400885730896795032249718060609577431,10347393257869703862618063533631522859813677669827710333359669862947175403145842470547874501927384,25560134975303300302390095514910656915464054031017657522913678491505458690591377531354,646734719126170316093619006297826505486693760457926423275075707355,231611567206080701406836335905310052335120493405481897190418995704420463518172,28272896387461023120951701160316168500597076851381573947625787369499795933,15543189164459729763735988336527769186932661016151639142056548029731610909835811496414,28272896387461023120951701160316168487303823278429765723606002021076967903,3451281297297488173944299458046407288157527446102665253105127837344224,21371255176441571993220005778322444273016319639263612262793384225870871062647201276385,28272896387461023120951701160316168500598050525896885062060612222357545442,9710658085318415376843272355876841500425928027492925153763,28272896387461023120951701160316168497938215261139690510375913371130274276,231611567206080701406836335905310052335105206228656887454404268074593375363557,231611567206080701406836335905310052460349722723693107255060596650009512059366,1715311621879272538744255794857149247090506761089962991346110170637201720805640550697742672359,231611567206080701406836335905310052335105205173931957057265637468015622922728,3023870635174733503505402541927489137435989595230489648267647584061399983849087465,10304583293725074933882804448829933,168166490389061854405057472812550398447,20771693301650583997653895802986992,127329805983561233999767969591578004964566597619907013842150881079567784251544267983725042,302264220284781502168408565,37340209683285479629303,168167139436072687883373208985420866040,21371255176441571993220005778322444273016319639266935332782846515553130580297902137849,2337458098053444064111866978810,34805644968093447614100049051689467,960920494695207216299175896231100003254692897298842113495578540365164408669823881415132462597716704436735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 26351646110079472890838154726536045690977842811804927758155347444816187972835421044630276790123347855126088318380692063465282670511356709997680204107012000149098045780577398482431014352100503590031593474512431511124075595625461120487912553630138823503490945253637285436832507869695153454620668711485539786347806484984094758340206563688642028307396461899941281712705957388635228049340399360593740918127513825534734324823692585367347822651510426741458586574766907646525087027411041615079584178258925285636688859704360606107053124114803464446706747026715664034764271252131226919150752802875384319099529222322216675998904504043338175438032237492273670552259148458301800206842755702194701953945378927684935813758412252331384920650058626810972598411885291692361315314503720537671341898517055748062839861187365962893088497942517983661509961935494281699077356363843125965514220218434194790667405811190378666590823233538360373889771529428721593943042215260540671187036469987887568476080375139559478420778074207879564648123470462616248456039421861588612780613895746796984769664773180872371805834989806666395667964787252810039334994728291047443222822290321014211956596354342901692508711539609238193203435112068107892799433028705889866008355431358895910969757622023340782241039589919791209525051989068779525354594413585696812286865753235103919719727223798438344738163115492185985924110856861614461819263979271927534543021193665917946781885549570963013882793278389852863286028909617135872554739476773391492659030828197454255581813785926528199978629249537412533749027573498099659176044031583395707505791723604871911767177155273415211327845496375113514396007125316958084030040699972580572674125290876304026147062704136098301788203591759712246240461197054701084210247689262419078649857417250283144542898063824177448666478597477359490993157077908107452221238799462704294974600933172173857482659948056720893613341117311079342037464637545789325469959466764606765441321324634767215597344249849494835823414070130011101461274452994976418866755022757774943755303329080095469635155052602344241067909290463370746145034429285968329347473928503960555809979693501330316523130087222825543860912496149332713296399768239448731877961990368089042830607153613031124609475229728716275344395642386953749573655193503875208086028812200961097972105491397931457685218391442007909205188942847478127936083242010140090306776269847715654722336821064709013853074631506682109138881207005309340845483800154072083035930369584932188200067175870054138873496073961710064937556218005482972495291959443366935862095276105664423871617654009558263054066622973595707335678834873257713732675460340512233824090917973778076491347836857911599276730915506952969712999083777896392927017064084583878416451714082204580114226049420289084876146836060191570393447773028395388003440030277832085895677905699787702971712487117326922616708984874247626478639455605805241278972007180422577539752870151548259180006522410692811158763985277758625551468968850135101981400548852886571552280011918644646432155683419173635163000103689556582870010899032369298638070815007991206399855121902483705614545861214290866088060529523717598949702549881283381875129165415335214316284611985211755491148983430948888473155784306648325359175927723252622665321660821343764565282186599151628121556064)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [56377825827973983314438,249913038346299138246847887142071050761,430406665797251917004546570,11151668551386517353973143428793454213358232080,295006385145924310243320337,117300399104477446076327248962744239495179066618963631661152723639138641049537345732722969749116625427,3451281305533168256402666144179058569939214645687493348549406080115233,1802649865276115912289163092520,299840317266700586930938420,299840463885652532904371051,218841106670827722264290225,51428221700625878748070200208671176879212583449239149411673083,3486291835015143842081210901500,6277859094314593413833067601786275670365974518752350151678,3525799527258447132141183706111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18580700837513019906689132216387806628844234394551890189150036489751114057355886053547557460264188083459024680944098527275866235829548687436205217912064827896552421165982564648503064048013916594553325128196783864275795886656278479686311289027857647666158021978794739770956594737266072518546415951620793786522440655908871109925838332971868993373888781698768716490572515959616512536150568130307293355933586277513193618064266388970565430677635782061463101504887335410717160884074072444557717369322377597174927501821784946809940829501052096556941056999160150022849099833549635634328409067899909286032892536006705950729514277506538438780655050559046992407603777358372960119462136660330151256075007834518063221801107044686313244977159412737255569751877369155983983255607037313365761421079475812437593781344895102257351486959390033611249314171752445254945636193025501016915106630659274012998424517859885739750925902643911334764631830749899662771714557373339009235726000041353914077626271245748377077680358366515280054937628473147878583240889443954847567079538231246967364247772512884055279231526641193730228516468997814784342524879116864914332149887844067186284132189534795899541208927228940702983634288932239629232977437595041482454780889788899175427429447610651680531654329254444651302739370342401109831917215463671949236429447755196437439264192691541905611815105382436444104607516733484013485733210326152585916614342029722316364306671679584883464199843620456243109899204264137704090329560273493093246886089301400582468764699412417471198731058926033849632695019849228325277946451017417286868950243526133627427767707964126757413722925066778961103302332711541329094474103007631766808022541985255149483726479716962172796577416158286490626879424348562260724581789734984041544074370863200981394377601119093175336265556295395539486317500553217257562555611235107521528714584228424048241961127358257048078481141025901689747597969672091297937937206009924843040962367016482270524565457604862697984619532950363465027509791385533534893552733826809426451554205487870763600337674596460354646804579240877534315391627672178122682182125562067682031152370328998825376165351253939675852328297993650873783255404749769388926464845444109003071090049228810490822846893044852124234840717598587811094238337017973438281160757805995205548812474730101184818636830785129227708257167935028643403531016346329544725738769967948440102730123999971763169535654676002217023067095193654579184504169725770754473846562791310229908878611613564337278892894487913278709425181015642150438952066031976739538478066815877819287580454273717562883574150467380124659177055006243240142221136279365190265932885915098345698260509501250798756635028477527773822868743602602665108703310641522135081770781849001496391786573700941173941786992695166045639839641112768975814907895951212507636975628182295131546631556348556421694050995250393644118520055386404132504176690250)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24015492194255642137883793501070336,2337458097758224101338476225609,2535534550886664375902510294090,30505942512520507732433790361707595,2228553225847157128277437031502,307103760846306308242842704,766340221473960261763188246021735323655770833663403100,642511599809138600658772494793726065517664,411052931922660649335399521,4040782583748739252703300101219,162184315222353895374032518914072781924,222468326869411807208186983,1897361958552213105924803263736299948907713046889590672999626721989718805496145000,150907894869629232363822154123395178905048761050221,14318831185925114397692321184740960646490646858495370606238449585414837214045673602243652810384497,513810151120622790387410034,309522350427382523064329335,299847252377682208361981048,37193104151254522700926,29517529034201848128639,51428099047101795059464353510246405833211711371928854438192265,233350430349677102063461515,28558900509164714169720502517015697,29856974723800044570495393638950034,22068380863841420196011771655824533,2337464144601003520923533878425,2773151323824055709160515970202,455783187248401928799528092,304682955638128525574448285,3763492480381408787072150283422,9735178013972269598577005908311246447362674872550835758240,1911609144309572045047866598563,2228544761005146494850167874724,83492381861,2416744297419774144190507033766,3525793483219698919139366249640,37488251812315718526122,307093872184388356607845547,1897361958552213105924803263736299949755184927887879857510416186489604538527524015,30992789678531565876379096182629552,4107749086650344626,24015472387221949565587707439228083,252573441568105699873661650736127026358,22716853391916786698027702912459959,28272896466454884555105829935155785787079054013470044216406595981195191480,2456330566888990515668637721786,28272896466454884555120794980279113198112188410788602620557093247192507586,2535592584787088897419703755971,2337507665930563710560560653509,4129919095934146479936617915598,93546140995724400983187529319353700881857415816408,299842088370339622551299292,169495718384799617595987593078796199133,766340221473791481709195460543857489850484676630521056,766340221473987484352541921098812393624365375120319713,766340221473922150138093100913827425699738475623720162,766340221473954817245317511006319909662051925372019939,27747164064665387050212,26714002272551601186021,34831578539479455081702,499298908349729660140627175,305890112173789270858409192,2535609513881066546688106079465,2535592584786602458078922712298,153551437575069246501987563,461828407164722774384026860,374784861591768865961190637,1257898213499882300444222694638,2931588309728621241824291497200,1257818414802435851724675294449,3070237586602492414321707230450,3723869934872273547237672101107,3525799527848742913905338262772,3723877190198438989235613902069,10142413177600879592782470374499574,10304702164991035048625535794324727,10142403264405468647333385704088825,28272896387461023120951701160316168481986424388709012736871196102244836602,3783299521305104720459468743931,28272896387461023120951701160316168487303823278429764543014381303665665276,10142413177600879592720896649569534,10142413177598518121249085675250943,28272896387461023120951701160316168513226041034116596298096737277218202880,22798626846204369433636498041349377,140908553385004486398664453036908520707,83085918455395565346629861907813147909,369124833395353210877124333731382951347166697825188468263485865656744028022022,85080896392761338567880387636350821639,696978715322154376892464543856469834507528,2519867473371206493118311470124954184939489986818312161919238453701177498126198025,17039816640556232254009918674562183241630754058,766340221473726144171514352004462262489326213098480907,305886717522455977111168268,37635591797640520967437,26861305925578472137998,51428270746473883809065919307012864751956347032083780421395727,153549960592523462425421073,871576285513700948363704837395,9817855000189346382991518945813783,2248670961509706489121953486469736703075609,1693415217237803623514300417198781477168411,20771574454571847300544949191091484,37487819466751491220766,1911606724244071301171686974752,25232347580762146056643951582258467,80426488422842692091543670151463871783,2535592580064145890018564515112,2535592580064181927614629717289,112925363625532513297150490691162706885348053726819005962416845380822999618953396688350135060404249909,307102579209641568996369719,231611567206080701406885378764177596267300518651358619532589979691870853113149,3525783811222792113367361430846,4468072241212073281,249914985616113687513409904506409002307,309522645611318701143827781,286550102550648480237823302,37488252056408374027592,37488252021224001938763,26861486124554717537614,36601619232245187126609,25231872200905842596323598260544850,19797979183146072394007623774643539,110348280337824833009084591246181799307020939502934,231611567206080701406836335905310052395013514432948574375367329858519841318231,696982703330828668123036808334367241250137,309522350535431527503635802,309522350427358332196889948,85080409535711157093089782210996249951,3109852884902137712962876286304,696978713942792017952130642326770531476833,2248670961509864946656350574660313175958889,291384920349360462299768170,299846662856510779992319341,295011107998866309462500718,28272896464809580742359687571260474284422043256595680577591408317263881583,307100955878227854523049329,220049884916461150569637236,276871759909884330202277237,299840464822645351274390910,168831428380554890646234972795497260417,299840464822610166902302082,295005647204103772118820228,36602375751213969745285,307103759549111285078336904,207957674394377424649627017,24339961226686310358480019850044814,20122418451814796624212279523321231,379621155166037741365798292,299847253404608473027356058,299849024292039552365536667,164842852076133238742615452814336107936,30507259837899193614943741500401057,307103759801262286407673254,28272977357814220494482562253722444771724767638642470265861831037219087786,24795018356953785476524,15254075620891415865506705872922030,270826244305052601908143535,295005647204103768897070512,257528946796050267701945778,28272896387461023120951701160316168489962279309613677250842241655954875828,18580549278815228402314608736249272,24340010752750362510993420037793210,1938410545323262848902126572510722506499515,30507259837898603319098197885756860,1802659539191339920562818164159,1257898212318335824243342091712,307103759801312864211084739,51428099044096946399521786301811619236080114981703756209857989,1499385808387817013599800551885755162019081051320102002964766352727701210230554340078502749641,29856974723800339592255804840256970,3783299521305122776650426033613,5442013464301227563433993512403014267075601878,309522645683363088960824792,159523019376488211987975348291443893725,299849024292004367993447904,304685907909820435555657186,691534197289249229637114900060025834218982,1257893376615039324939317618154,6277859094312764573053045571620553645386740632913014302192,51428098936341526716117552788081556974435535043987126172001777,307103759801348048583173620,307093872112330767941445110,252573441607618231214372233678394140151,10385831803403281015463050269533690,421300393906068212545230248671210593403635702800992089291978810875,27451890065298370504188,309522350535479910310225405,3451292827280294348092581162271197340251452618689288066514315317716478,37340623999042732041727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 276957037963411869054658104921167176658955030302440362119891730316394659875466706474013295836887494579097181459395238858863286884314369578472454050484063408695804190866592824448893565490429997957838446923608593988917058517383695188016775110647491007422188618615858434696157321742779177343786619530561670776889493450528971722338986263058554015906541511914015791905437089824012154523993468873217847424508547364970223582712253059633827390604737466984361972006278050147628285198676101328933186294369082629428845826812898501822408121306982615299837420374705074303818123617592733393529699363486202381189530081206130962630717572354951273308374784726744990358004426885643867722286103363378386991884614003841263842680441042898915225391148868275131207555892403045327098327090060903416410428660248788408058820264372074625426056075374479030145586711218077492081745964841199764186879380323563183083053036749320046825844107476629098971002791000002021618918427638372378858081939323388665885305271603045544533340374096196622712386673756110925393179688029490310260944781832124982081790870568653482707958228701717259281603377667496292637501127203926936027407129156436806188796723950806966266619961646868735438068222165851639837571652326849725308638332901615722509904028231064996022673715801373709924890492529357574064390376840000558613173335899806717076544280932980129647052197133094094045143319761003967026147936362809211531876563453713335889996393985396004812486709445549619590106075103778411043253220329503001313340334868204729956171138757063181717191492102497447150041612647259655703946105098398115695048991787701799285077672006369311255445279418222831840540178677942360252315421899501449465697336967248746368853647534664156360194939560348147204892877784990769304265518742495077592866934000244013464511198036710741622630088159995524249659905987110191093733640621683290335874734526865857208306753090096022460947718924646001987754203891655278619349901683170361002053153977985243057659964003659864814458519467915759466552418703637232339987804026128804605705636857483468984428472959192434151591486700543175226893108284067990005699778587434762332202807671917921689396054244670221165445006470425493606928045398009109481160836501824416839467172654737940838907471895106641306515536161271405800810215613598093934637668195645979284251664530876336600879517975586866534585791787511957157621909816276203445252974455305535866195231013743346927466299354633479099741300452054852638080559009736820412948292278517663336955270368685508766492538247220484281032030850910997688375846598068935894930218511822512163661866638578073369166682796899829185369007433668794435037263557628655777048578530934740700291580442392063228772810319018703182848994316691221688549294401765503068834526834552314760688784346061186145005575312655511762538001306090937321193002703262413642294950073613544906795454368434416995814612415722413513680119422019025829344328601489670578263249459715031334478984608649203782971040256264238757120417180800595292828367718261114954042109308487322269809691462453510049824309400703674032880580379932934989322420345334249228797702153397703167672334679904898932825718447783397526276230479144302073333404413126037860171520362936296665869316512617051196369258443890973401011139413310288105980040571857102241431069811178499634722496368677434360585945561255243988773647414170465416959355544239965938970435899250731922325990533345689918009773191183648460527948498946537155244780424000362479943845641898639233526776344652017507266189679491446633189928353057127703717642977548720719348738472562867062751894455765153641215095878471718577118177718020933067948379346466888223248682734000715621995821194602512907942380827072446)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4558181610442860032,25475964284228668315058909844973057,25476925061108438540461566844118530,12549966921803110735708943834319300301585650031725469858137176045854893009785968171588061346604553,3723878398533872699523302991370,309522350157098365767034380,309522350373271147880818190,2535609513881066520299827013136,588075060921531483399199931770689956390420,1328619227943772030292357298115928788182549,11330128952832257676759910167325123303580149274,1372178025552035681699129631394055222371869,80427868042647220530197195795442476574,24339961226686310160317237124539935,421298987491937621204050508221775684526974962092776900264793089569,276877220794718876200478242,3723878398533656513543022618147,3723878398533818643129607956005,3733733552221550857218802591270,265995117098340190312310311,18499736590530773621099648954541611,2535609513880724191750686418476,379619974628471217819821613,85080734143383199721626390246577940015,1350402616338675437877422097699664854394419,1531978384009168790980095682900305212595904544888362965336321269149250654350114095438839883323,10385831803403870842890248682513983,29856974723799454148540266781779521,85080734143412216007620714575462934082,299844891680778949317240387,19797890041791246993900453969012292,28272896387461023120951701160316168513226446840790385787301028673833313863,6277844108440127772963568455536746638679027949230053336652,1822467786679834455706182002257,1792736672964331551774093551189,2535609513881066581883485038166,696982703249649497591336151901919766652503,4995971333752116876911113419877538653989447256,6277844119402862054582255065933770614578093524793572566617,253228318989209752806616308317693290077,309513494981273472060663392,3723878399419406447471489754721,3109856503562993133414639052387,51428270749467037511830346200554004798442933703934360560215653,274495966981184685871136544758338823782,85080896402675740247755807804422825576,6277859094314191847969670437700941985438502452827715413621,5149771112413043363251689347207198965239669607363874391987134171326073,156175039421837465366553761906438271560732356442250737376265319261876629608108106329499261,30830530399284500837738257286866559,21614088787969788127084938516675384136346531334725131331140101268022659771905983325841,28272896440118173340559786673720179614415758926648546706636555714676795063,25151891505050265019298083389613752,37635411631660360902329,2535609512110034963041860691642,421299992171521224086969558677020870328056826337509269468102403774,51428099059074416650776178123768988452390561435492998171731726,51427534977983218909039323162768446466410453937631375011653399,421300394028673839567312194440802264785678992202314400956767676205,421300393906053246037445356611527782342498477774799258303059076917,2535592580064145857029725792057,421300393906053240921922017010985201151903134648536909169223411520,658865096222756300276057617078242356537200,421300393906071205700315697412038128323565311818686300230113437611,143573987109859426045422723119135860654,8544958625438805580740252616410573044352914877482549873433651840579712953428088577084861939492815,23204007592447390921342438517286866,8544958633397252476931225775154531376424202705764511637303995465201425589752637624150000883705838,70000534776892341353793970170977615294120671923450107266306645653999113959095069044067520695574472703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 138913802591043660724966749924453565085139628796146790596410382613985300747904286598844342039367908459142908359885694874397603889768606323015397561321887682349992573050123057107569805727022914353914190919810964821000952221817083932029666822334683923017735192961415099878012938748167398536408553344317165089675142597667813206002663991186642416378429738527713384050787491035793877865729897826698275429711247900848885242922323522370655511263096197002787491055684205940151572030316443480426073545665084599507626197243974851833002399009418370199894825162622652810431436813278803746097130951082394525755126871710473415144855756924459722471960013454196742934244149953626004146416765432212508934807108129462634238328027301866546554844119902704150290807782266297527050339262956576056057419539710360150812567451375511382840202357116605073429876753844297788355515823088979594915762897680143108391315865857005681381949290954356761988857154509681127758879020982434716808541403079105224920105959718072868720119547869601485006755626577034923896608499274165249863275500772434698247376119138603508709098872799984116102437537812904246090197941221845723045458773501521967101002349610607195338399120583712514753704679112729586083967098991782852924442077205958643575923238992305592501937959591085910758129432461266865020242695582300695071400052352626224013455096985270476000267725674289355537079051065924495770627894928214937818731903555757359803434494881572155813001223788043872393235584976133900183052413009818327813316427008557006171245246422401308482755421061231586252428351327858664066776642327217877889785954906446200961484334884410526347825817872813165058405302818782953241015056721773341060577241698701232427752946714607742500658950275820584583980385508374356498386530190366138630068960750895554212482318926227487876772870958684274853801621628532264598332117811265380703190366201630676756519684725123582086563475216826910348713029532618075462563369444673440549501553004728271176142358876851527259278127943970540987787073046193548077325131459189036853358320916260499456910927226326405786064846461788614759184980303191825055763579726688362929088919987131203325705860745767101749097852748025249313675615373914645878546510750062040714293775913832576963203887299776742131670501681224921881711435247163998510348451870815049529234805008465199351680717353772286734046352024932634454525269521902115652968453948891152553928147724512470030617656356696148075780918715436177664662116496755018919080863256242156422241507180374138793379604012699742856237348319652085581104081489651607103308915323669361687187894613936609986060728879133765800737391894306759310076738666390152617224448235368063666871262069876151975929840905314322697093505586225051345750091756380818090743893143352801559099697423526038866707259876160826137049183332174703060385642855578555499996196814296860034516370082032318119998820077300477764632082316458165298131181784584069076260853482310911672968641844354478453009698635561372375050798383364385805860704393787951594205052510109960878699530777105965269720)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11062160635050901416697838332040395247630821510,10142403264401188930617701942732935,1238086335986473258133654644873,2535609509748077029896919755000,3451281304529494100632666803761945549763847551139256911346450010876199,31584104822205691111720,6277865080624898355348023399994016791333750963527411444071,25232436770474742363320628578232680,2535534550886862547481059174761,469074434423568045751544170,421298987737100979646727144598462600864559182012798678683750902130,421299992171551161486687050853985599593302472425065088482360568182,5709682305021128763554418481198096366590896505,51428221700623322547479787753430400817884980138404218712500606,903974209010588070967430214778590519933714138139240834,6277844120132363889954471386216678844153323701531928045955,696978715322273208254870365990496103868848,2535573241531253205581731506617,421298987271162470289465586449506574975022662314468946690329422282,41524357303595757696717221703770944819525188169772667098927499814909651422,3451281306940244472953396624257365352164061733599304052666219549927935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 77127177912109103319565374995075482627331717483590468283535782557432099526662210139616570427948173013210675284186000012331462940366776138053040930271620084466802409582655993024242466464691832667847096843274862567525688963416031295467510431778499123562955509467858961111653030547456247832215626378865681624159125478232550172027640581386974876965920497427634673154563054605565801225093281026733914294090318712460496345119675443285645473431374613054963851850972050310478095492972801506540253876148726509229321430593657522821110607498790102480741056469814751463382002548463010323490571303588138170474156997944829308787088486666381119310760774671891817532484489472385188811673342880811046846981695592798464147418057896380092246908056230437536021087524099246055572344783090322646429335696983795856619253586833201280052342531912833895020011271254548466210514972699804786923448683950220038513749635908049772369030600075518483408379876009163016934843524863999555730081732190283888094050845135809609673184031595264029608164308636462670037750135962362684076194235558444546827521497935537540565216826327440595047274759490890450763709018836034517440868252267688640609828736240673125894699214254267653295210803207783044499903231401972695988677952174789483818375511381942015738899699523180977679752400856994962068610732640144560522679415293014154291221031754525051275533681269528597003942412864264621968011390838790078661981644121405817846098662769096049591591674886857543170034901300341329438919375390477285459205327279740787772448320129422888463844662492585040196884597223094249990116432456811716742050644356372391447430502050167210483144647045497907071331282879056196289038690404557715507107627240999875657328119080880627289132828416404916202352149605032802925689647515409044586280273500592044440279457253655585576408510462745107229321509054778762279981591255613251193370947055367070834094587923369030683073782910110004404589118302780152981273562506730073439665774106324230433903271667045284413648185861556185172252388219288199740123800288816488046842883594736072316167056749876580591141546469896020420733615529561729657607265699663564386807203631014143390623165313392980888661091345684229690024891796053260173331453891171057392623434475181839047066275058110171331461376482554307125444831745513048939017667262646439983301491720082411587910283901860247069293257169945020143383606082191631787192872527539026925804084411675782961985059129630102767738840170911363352992620558720195955832004632606304418495785448671048541422278317902442684767786699459017552805731871915125082020530106676459169890983063731583208716685741615949984194848885144953832484512718167268204564282643458847750436887983663962730102822974288304824705527043015485201323530103665418376595699588531815218491765245816817032962628000312384798783469804953527327526741396030427514487262978063174953926605840990721990685892284381)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11419206664517138791893008950116418564679084603,2416734624242149623488997403262,6277844121593865527285374304420363675246275219506817542846,766338393570845201410457932887778179019774413224946533,309522645737428285191498600,766338392143570284785591852499438127258108430688594811,696982703330798934589404045295049274862461,2535534550886862547480253868926,51428099088994276698327123949028817288661700962225814039309206,6277844127074496667276260247684181797932336543216564579252,766340586849135476897243902925670293986128526398860274,1792745134116903245682562182132,231612120087267614149912581348660141191625869672823560134170277369520416238591]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 845145121045558401554611198655537508786183550093703737823598365590420809286189571124836547904753599079789784306375599741297389824630859215214711473792723686202666333686753044832435487703394828656560527037005832141767537936671530926409642405117276384279363448973809413757942065473554202834046387422457804445731870082942571921092787505481479482433623295158369815791752135061012462080693157074649672408392028691510805557882684040224284309815594469584184203828507134329282663963597129859303718777867527922223897534778376822459909018021380335912469138181509132762866502473170965295146181872590017531095792619847586645516059446369975289401919563477643566611788650556617072637670981284409606552572285603730980990676706186828618854137587132234472493850373247355539304352093798182810059722533895005168022135791488156428193426318154867095703206499491179645314638896720854567293281041178768111851743427332154057820903678474358671043482716218829274103165784825337321148977588057124244422094769634885784619619404519127657814231921109998662785661559532437155275256995333713040134746531568943264430222711665090604116412927920114232289106643970967048089441969160739219798066502261946474447286881660954594763831553570758078022764227324087536934701086793397742810648589954601308039967341790471281911086806393376220222304232281170558144510297030818971566560038346598016413716697533162426183940622350827606134843121236028059754111993041390693711225800454296479125651786812872757773946701529739175868066906676532255878205399585826250850455365557579252215689850821996854509747671468023405406606327265752799800173979063829798137617693599819086890264294936028911248246309485996975494581888986719268439394407260434921008121819717904804881778478124676440452170231521873022582764256091926175808907996191808476245014171824809749786928077542611184174738394891598973545966673151012555227999680813264505640882650219059553687693940164129809089877284732043573164725666803522634122949260848651227592843405388080147712578819137322960423725735182993749386851117821704905696268983453613469429125951423183285722484603862139474392974231740987230923239506071202801344889562708741076144564496581767724831305841953551150525440329108669932082642114378280234501820881980707319017448196330583231575927413028048092040005209394948351374516662154840540761060624277711970018931506186678169368491933486127858526673524273232431973336750650965052627551309106718471482582534144885743520281824765982876170511686810887182481974336105898247454407239108037602650359129970084678006699362001217839666467761242244573763955507515656262345351633565133860343647546616322663034909233731476567306575875239518573262259107824156178904099763886284633443087404289709494919555632200669065310523673276804915227597386756438689284297429342156305455893214756467561469776140487871761380196679909850334568385245)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10385792145795528748373012304931944,93547167009713169529491192932060318268793273330857,1043085767764001638191310573181628294760950902762872209184121098445869673831053172098898013355,249904681042742823795219638687345454254,22717259503954093588206726867987631,2060145019929785963570591345840,3070159005391055660314035694769,309522645737366701533473970,3723869934872201469844639755443,85080734143383199721572292067951684788,2535609512109260299920655527093,51428270755453349734957181430986024418671605234306235261365435,680636520592132038016979820284234238831805,85080409565408413800796561580231371968,85080734083981415483359071761817644225,307104351286267039396441284,3451289536472046940256763856112909751937957012798138855205678308240582,766340221473922150138093100913827425429520272651070669,766338392143570284785591852482513017560878749764005291,83086567542028948170751430060726693295,696981374102832873534429055931778861936048,2535534551182082523452885216694,26861305784839908339128,2535609505025548417440689434041,6277844120132363889954471548485870072390015094921915248112,6277844120132363889954471386216675215752533355963360882161,4192693005728410997857579370232430473524498041631528370309337058618879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 64147931573054197805254593276679361645016625093035550187468132745694007133630682686360240561888250217554424519980643350462135607576691661682423030093779422327005472089314771351637039448621513733030825783182733317603999511889782292149643342643178812896060539058894300654894212759080140403184758793759023629367006132719192203282261038707628999405259231318744544535048628166583532994485165345573333610243941759291656815524035586061843577441746164540462719856367948557869268785083328489162780751423459409408183949001662232713742690648778936482207628192309237631190002524148340050496722599684042008165516640700679275358248553521514007831048050143701815397194202706279960900692686473118086422851637742848579131080383577064076295109667794109718252591363088134458827959773742604333527503223719084708274558577921594281873880876849727646388491668309221057019060601306362107809157210704701408900679734865280543878894802698174475096117759624220351562027467165026548373798216253457055184318535205954869184482946016783312167150625228706643731788619782533403558773519585717646674485556085966398675206865796910909908262296008888447093547727506855335228159328358660206836883504019318299828410987294714953916599061024025695325276849574126410293511020788688940463184215629675258266930860074116044709634759812910539079239169573805663078471561339401640547937679851310476584537186254307818703188802685905953165327155048225328365411860709362052100345872534679309840868983202708180265833536308450011454541381130296330840872105466253822992028828253843862300091381943446453367880525656939583588301507776515256458983726642822409109817527710487308790208890752449510524986255649938023146655040979232942365544398549414154056963205306028834970072739404271412326403841090158072158475502878228220135114612390600935203798106596928971540205077732903253025779362009489481526837548197770483644535030286655019048247347005101111404477863231439518140183481256527238842707503783301599965582990851855800689531564580787055970087037600351630790602684708768286397717348526354949250292478467537082181112837635487427134153183207903628258175094724112971092004668209601149870975604597179457603345089283226726008890439847944420824591550531230930160209777590641095969387533375310167935892002415310995496949642667210650575412237963778012947751486297168188139394223507317681726175044899791979558353048928666813697257179141842238485078578221736213643690904692608189295008718681797904213181557146271436186403631798357924744260752446537136135378874619330971055072810673161197524230370005125871488792923152322406912895303195845309198744200287211754496699741123544763728615022550794499060521577326216046600040959197828417133158353438041614495974058914718219324762094796765074135201838273406966834650837408678849977819369323936904055583374711241762306051881800843802174306437136331144600486533688987339279256071867861908072006187106166439181645116369337326372216)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [680645160006038714742878394504207683464752,6277862087469456013016251314078591379613644477793174400564,2773165830933891084710612053557,11419331910365377139830467886962190515456683574,2179001773910124901888246459980,2139382856949714274574507126350,2139393737282090806237079481935,421300393906053240920762351036742702549214432437032619327532936875,6277844108440127772963568455645686577556007628307626307301,143573987109859426045422714321700990723,2535592580064181885826744758024,309522350535433719815778057,2535592584786602453675776192266,766340221473960261763188246021735323385552630690754357,83086567423132294767704166791327035281,309522645521213711971757971,290177175950145438522716052,766338393749251162998702918020062892183293177537900437,766338392143570284785591852495812382835008642060005270,766338392143570284785591852490975646520814822558674839,51428099065049033872297610537179684618027520043487273615241112,51428099065049033872297610537179684618026634581719953651937177,51428099065064379862507928697405695486850719269952819106819994,51428098936341526716117552789217490762948051843172815710072731,51428099065049033872297610537179684610773079664032178603700124,275659882268902548737273757,34535655960183509004190,30107680711777067642783,6277844124516868801947180140827739386340975023286893555616,766338392143570284785591852490976384408644946008354721,6277844108440127772963568455724930457286608719158606966690,6277844125980333128085439238816112735995943599016972267427,766338394284469047763437873416921901614284929798385572,6277844108440127772963568455724935293580182988034011443109,6277844125978370439278083059031424220532997568839590227878,766338392143570284785591852505482756356216760934215591,766338392143570284785591852505485265131451572221783976,6277844108440127772963568455724923202698655313672942268329,6277844124516868801947180140827724878198103930026180620202,6277844125980332997417010341175742766060094345217979068331,6277844125980333160752546463226205228479905912466720567212,766340221473791481709195460543857489580266473657872301,766338392143570284785591852505484379687736034163306414,766338392678815393469233007226347382060454114634379183,766338392143570284785591852482513017921329452507606960,6277844108440127772963568455665502080812957060477784305585,6277844108440127772963568455705123416362894729580868153266,6277844123786117983281728681725894553016637999738636349363,766340221473987484352541921098812393354147172147670964,766338392143570284785591852482513017993404638731579317,766340221473954817245317511006319909391833722399371190,6277844121593865527285374304420355213503425703245579169719,3451281297297488173944299458046407287345983440094390633766226998996920,6277844108440216986836056856848354593562716924695868223417,187506403315654023822342843539687984487058901779306866551802303793073586168152332394540986,51428099017162932948168920101820823234024297865006961493684155,81960118101316944180413030277854829475269407983011438450814908,78746242012798963629329106093172504270225001995445852780212157,79750578290460832551542832400885730896801378866560098302275518,78143640246201842276000870308544568294279175872777305466974143,9637098299356852711642071698573626659611075531350911102912,9539018584741435824707137488836006871859476227531160563649,9833257728587686485511940118048866235114274138990412181442,9931337443203103372446874327786486022865873442810162720707,10029417157818520259381808537524105810617472746629913259972,9735178013972269598577005908311246447362674835170661642181,6277844108440127772963568455724914740069533230422719606726,51428099065049033872297610537179684618027520043487273615241159,3451284599355528016746769190059188355319315672695892520398978840670152,35421856179289668890569,3120133663977453650194103456409992299250983158083210146840048643982599937816342474,6277844125979797714196037315406483550044270447051918421963,3451281297297488173944299458046407287670541607834664788528538497200076,6277844120132899135063155027371405751784794508151435440077,6277865080623471080431398696182819683650787532980310388686,51428099080030522004185707305540979087820081544285712165515215,3451281297297488173944299458046407287670660464587022102302320827936720,51428099017158548220238583713481181548747186601598828810743761,28272896387461023120951701160316168513226284512169568756721264239503126482,162184314905402554967624289635704156115,766340221473726144171514352004460048861897614110896084,28272923437921088114929189005135641378166295200494407162952426732419166165,6277844120132363889954471548485870074013346666971703685078,51428099080030522004185707305540979089029007363911336456499159,51428270740482822686785213163157560287314119265630273563668440,421298987541004406678311698199970976291666552587016418535811723225,51428246220538821236672283056267940543312918750758380628226010,51428099080026502874683047322515918941231779960099763685568475,421299389569775582707066107044714212158470140560912278893645672414,3451281297297488173944299458046407287670234560014573131838984126869471,51428099062069033148855275026678368410052666926990789319208929,766338392143570284785591852495811349799317319722610658,766338392143570284785591852495811349799317319722610659,6277844108440127772963568455606072496298749213581189066724,51428098936341526716117552788081556974435534989783400604643301,51428099065049033872297610537179615286130879682747779369021414,51428099065049033872297610537179674707252765381000974526984167,6277844124151493392614454411276802461093213569279115800552,51428246220538821236672283056267940543312918390323071853801449,28272990837786751630632300792505072064377823498623777684264777637946601450,6277844125978370439278083221300609403550313172288346140651,6277844125978370450168448353045510232118006512153984905196,766338392143570284785591852495812382835008642060005357,671417287485988406725943544036186763061429962591721842904292765678,51428099080030522004185707305540979081775452446223561408262127,6277844125979797714194707925131614764329437164015241801712,6277844115747858977961762793874815574241166033755095576561,6277844108440127772963568455655597351572854412445509627890,51428099065062187610051932343028389960810570665011576103645171,28272977357814220494482562253722444771723956302643032392527394244767690740,28272896387461023120951701160316168504586464838473033163177454272559656949,51428099080027964376320378225434122646617120854503819618693110,15253956775020424180203468629651447,3451281297297488173944299458046407286372348548536825836284453327089656,28272896387461023120951701160316168505250673148553292770430582258120110073,2638438572750218277232048158773850602581363688320938883195813143069172335437754362,127329805635254106224525216452835485200311389497420923972671032525130575418829732922241019,27451890063097732706300,304684285785520993182593021,11419331910365377139830467886962190520827097086,299844891680778949315309567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1395023074886218928792391961527080518462067273151547096483581857718749573973864008977754280864875434639120288671448285640567879097494172266504191264314089363975611305825732678137373743202617198881137899223290922529803384842619656303766534374148643811844835065616420659693169066793092478254445679552268464927504025842476390216110477276322207666840691952075743706085438167715208017405473874816075237243051884958103824913513455134317651478200173669559396619469996217481791183791006777770091726071423209961986702442421594433934237585830134275999451603045963560537453690146746512215260348674479669258828004832582389772609697947282592091378340656622541633379173115328433665225534964229153333903304542708932932499622299590324234596016295228021087783453493806969661080455755442645896512391083400752742944350661992091993801322911951358373832588598103584083810745674944784748964472224306913685329948539528152071246520734540026117016066940773821194734126033235447563278336687314384640715741986979659982134920795561782414140680423104708571671287929964122053638819967483363831572568083596528638484299192358494465811341441084694031381485729302968678537505547410732362720372194729653970208505231364639601788120980331946051793650498733342614042411101980042264011757897482359444861292952086403589009808952754462590360983666471912845184627211967240189820064122040936706295941148158717951204454474014156306928083624509734356400811280214360997949023408396071720643149909124645099584753048919757139465571881260208944791484814814725276528211361154335577665748277979696163223327178458653499752076878635626654651190136958922269135252778324780988969247957397651472493250304124591871556580722988611897318030962367902107650796365106820337772051286291676713483494336762689014209336100902637863366413773611970842723010258879489068878080800280545636103424054015644403714862668687813177690597413133937013783316731945656645925457435278178287235475465098788662341925914328513931151668787741549585965375218971959584403153131694526240197282718292822565255058912754503593436633812509435693696437204152173111444591870334517869579052654084010543816945467285878354202238704658170714526311160845500191677298969527315791895654518518146977029156954024466040637303039646603406802559481969655377346391623384540613481179857338850190807838114693955795203696964464340059197167764160312479176015429346530699640197483206582715253530001513680428304547220952849114382441277262892670395363590960522142811703345582077703546586535236970504172562546066879103622935116744438431843240609899311732645902908914068536964325993505715520100107481627674722319191122439265912361148547278074167237834470505089606667263279016768483384047769733296821825687909056364370761994847738058909446871068701674139862342748305983896509470959252449167002536673794681959231795650330129443797260554624310070075288642963698100178639636841738341947082103441620624791139603324913294523911113758167379294374989766258524602850003814920971894776714976467490591879341708947265103877242443030556745074062222105433180407963978491224490203364475083592960240209506063568990291480238390491280932819555843644131074599149049904496924526294944530529831827040398365815904427109285058228067608064811501721726013816722751710569875675167093162542619669939755931292942384045360874634055514718898618583968474683177698633)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36602159508052907962368,421299992245122912396466984284892242562864033173665862467136106497,280497946928776278099341318,2535592580064145890019101388858,5442040692207817740204392500713620205674475603,20528215254728510756178784722497623,231612230515220684545593348449261494160482854075788492667016530981627392536664,421300193038654023570819353686648622472957353910630984539958554726,766340586849135476897243902925668227932769094312243354,1393958759223435822679073894143108028838045,421298986486509786858434992437305577068601493266469336462357835934,22888965248492922829875835393028318418830432346106795233374285318984538261806556098719,3451281297297488173944299458046407287670541605414304157940071969927328,9612578370702998489908338146139221712673950438895587799202,9735178013972269598577005908311246447363449568670275973283,9539018584741435824707137488836006871860250961030774894756,9710658085318415376843272355876841500425621809106543030437,1263109528548547834792244083695254255348349324930140334438414057914045042962371040655008379046,380875691403497760033459894581297888092161030039454363627935625444369602523303,28272896387461023120951701160316168497939513355150482594939157477906428072,421298986486509786858434992437305577108220410817175774134534287529,231611567206080701406836335905310052438566997887904202984814325418784796586155,3451281297297488173944299458046407286047770553204184109922657341943980,421298986486509786858434992437305577108234919993532967073330606253,1185383067055470627056063520004497253469961916881154222,3451281297297488173944299458046407284911826864797835536778667590037679,3451281297297488173944299458046407289212192933614449311110003571470512,209388625717684636077179662458148101451477876109527508687037311440282046228849493243637937,28272896387461023120951701160316168497936105613197606073086274247856533682,3451281297297488173944299458046407289212232556158186694135265910403251,45059183764081202499648966519944207928120934793113826692320051954950222004,1747912155158481688444722428362730733978436389848047966676244440446178755076541722093574205622,3451281297297488173944299458046407286047770553203003518301939930640567,213367211608962929214422720443322668172279698528280416223979735157114526427531489606971577,37548951407837964491819016190245064868621378940616729288089806576753979579,3451281297297488173944299458046407289212163212172435729207667714502844,13784834426944886877093565758198572617840338589699585688771586240294015720938228917450726513193149,81960118101316944180413030277854829475272212230434795275792574,3451281297297488173944299458046407288157527446102665181038737706397887,22342589622554436528679736731734203726337567736507982059788202535028773698660910772417,187009080079244237180187461291541163646961004014692751439469695774538710751093845642358979,421298986486509786858434992437305576949747158318163118326578032836,3451281297297488173944299458046407288238607562079259371390451935195333,23131798860021138963740768131381258282161000902498798173666132111855874581920152858843,22828256845610868796409602208440083452998169435387297948246018688702737551967124238557,322075021087673129544927753756573559885420372109489609765113909024273459654878,15543189164459729763735988336527769189491136413259390133224234447791626022651545235679,23071712962653903923661728454999411970563520845304392449327087573944857445816123142377,35421009621313155248363,421299992171539187403950940844235002452340109421049473002341511405,2416734624242149630103517409519,249913362429097902845120813522861437169,252573928623278292400632431446867751155,20528284587834667214339868825661686,2047303558435101263395480814991481750958328,309522645737382094697050361,766340586849135476897243902925668227932709702698021114,421298987737097986491373890909286119718018150664384077772047102259,28272977357808596211327655787758047893766532292203108093758428091847258451,10142403264401188930626498035757400,208713946784002256839533280177427558750,3451281297297488173944299458046407287345983432838917020520805311787360,6277844120133211345495934456095387251840611532442672410985,3109834742898240070094595469675,2535609513880724259922824278381,10304583307029900516083010196451695,249915471938316951766028972818628391291,231611567206080701406836335905310052471246734725633162139755424051738526396823,1897366487754559254644126165051147321392269808059113449223388691486620387000693169,231612230515168020163196156213313928438299549771834548319207135746211177279977,231611567462208422669386613765779934869811687340058061733402923399312776868351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 23734282282961088374735057139712001449439432065839694078507412768222771093343151927086971235037611540683383780838039347744660725649324392827925031849930535009926179666989995239537268828467425823994649228788418634805663894625407023248162526742495782857055805791821857456688884910329238505133301658001180385171203672411073904157422239750163238163853449702154276535968410584577722681616159175486220018807312452893410988949837414937779463771534163722909233689763415015720645215394663455200621156781946254462267238553762527265710224597354703584708176861864874440401800283970565321539149396061312030809569998478219281552542647936964853089332620200185655545058503840109195822349052418500135892021607810929038412990043956641704593429834540566325343229943201985355739363722647483613682959447171489968314889501254052922208588681256748485265639959408254357169229957618955685126200690552096922031013472084409791718702518026073834553474186902458191516152091906193540071860909244055610869717873992828563359825593241336520860821048550132298323501411340338277797792850057484148489446286723550437333089761104462911324590908741711338801733783459928935414406486407963622637783950031509001014728778944271355818729050086893492005085345925606805894655167084371963553189085194502348007304431348694603463503189393273629615401186747960079989606222768110461309023457904857333992807253206108184096441984924906226882687548162977623413292684275203549419564414408791531720252303612423852698420711505550187585586343027378077318440361353649394808583642447529713461198133655812168121978291300786393784209978640051636428449760698351474321345255574388787948298577870850330911618848346290814760107840581959617087000875582057917877564210077812365140652249445119546003891989487746157333721261056231217877454161279497106110532259916373955565457477201089020161290762315444190014257456917850543919438189742167321344513697050367171553848365668751073014374709956344549510224893993481942769725908932860534344356015826040916367453444695721775084078735512810133662819972223679427643031337306205305628237124871902568358334576350117644697674793118713938248272083652125098507259795708788670805020541720902967132611020262978454026936972055854723448689681298880651584623488686769806346817432819589045444162832288738424514639796093760907786761575929397576050446959360935735109887042129443540337298378695956185057925140663175029731343850889254134661206697439656623881738740285537981151988131745701571793110543070029203377901685338015982010995950198276177210723517655715796832467460593323112675859857282120353087280152703929811768961568523371210614539643740658021304254229002851207892804447458563303134810724178854596824589646585098991590182174844660799627007443676501194051606921031351282498082275316557214052139791866359926193918468471933824871614962449232700024262990470506656271321064832403748913417486346858337171289023988649807866545485754308987861464497842374055309005530012286798466976281474612153214467771007858001256059140685881886046895836595494095310008467151777098211773385952)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170161873994436414613859260551993438740,9817805476541227246130353054200347,766338392991025826248661731207847437877493799034139333,3451281297297488173944299458046407287345716006355556037187875362714310,3451281297297488173944299458046407285885382522145305042448939353256649,19125044269805572754969377948557750537210947577639411459442081618070310837849924481751,642511599809138600658772494806921010361087,6277844115382483568629036902054699509424613390348975878982,51428099077028597641108032711550610447465465319862427293856589,245252951054120384636087392799660192591,28272896466455085422355373074338324122783985724824845974527710321268601682,2535534550886808506486970397523,4543804501660824444815410620576598,85080409535697853300669314743524963165,421298986486509786858434992449270008809010017868956570794193695589,6277862089297448178607574554015505437632536454054975222640,673062792043309612768098513218744113566388516989159781828951880562,309522350427393520863949683,6277862089297448243941789002835690422600461080954471822199,6277862087468117826742222052767074123224758027459000906617,2535592586705766480248910164858,51428099092004972167536948235591863066154404790392361426760574,4576211408288330624,1556484484292572253292841314935049043490329215589482402387186383679964005661292938482891043718,30992789678531565426005931521192839,270824178864266266725856137,270826244899602522196095882,28272923437921087869705948089159142865596098029033907077286243979767460749,309522645521207120807572366,147223221166461305807756881439795496438923415244803110872700498747349402564949201002836882,3783299521305050683868794794899,3070215825937757376390993589141,51428221700628803892434186441061619059100547444903259601220504,10142234890049179077453326530687897,6277844121960177633255305553776021755979805622017055372186,6277844121960177633255305553776021755979805622013297275803,6277844121960177633255305553776021755979895696211310392220,6277844121960177633255305553776021755979805622014371017629,34683500108955326231454,34683752310534458979231,51428270740485015028640196278236107290070934717159508098790304,37783489987423336543137,454573966659204268369425314,461828406966557793710748579,19473024826231028251872653708112804,2258268626773776076794390754213,3070233959382329738054484145062,3763492480381408760679576810407,51428221709609730517070618106239450041672003336234994176471976,2505867515848834523959157994409,20609305222235704370400897671803818,9817854985674709519345596144858027,421300393906053240920762351036742702549198716106211683159034442668,30505942491965964551548546917381037,84415876746694950045612314105944191918,85080409416844726540150763723418022831,164842852383184686497463024529152029616,2727366897284477115317350675260522915812685920262574635463131384522474690698556337,664311607286418147382338440656557207499698,1897361958552213105924803263736299949889054737946702897122098931597143537290818483,680641837260637130753822843051913214604212,6277844120132363889954471548485870074898790382509762163637,153552027870888401300796342,2179031998089011244711923233719,2773053392567967126222205531064,51428098936341526716117552789217490768992680941245961583604665,421298986486509786858434992441958281256723754109871829818365326266,309522350373323933029905339,309522350535453519615243196,2505875979804860983505610486718,92451040977720958919547723379846745229513591665607,51428221700625149246120489793833170291638063257634670764733386,2456293086350975039905994159052,231612120087252799587092696554625406965636848845455324883546321548621171700735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7857411900384308282152797757785964763932522690214762440691722171455591580512186374847683997998855382894669017517789774618131016263943873557855662077883746336221060712050871873192658003965350394759345175806645763929014576406003011421050536162571482588414041353770268366119180702252617898203984776497741782148084092460266645705466106568040548758584413964133284199785114115614048861447900857540336864861010392991284964414919928799662433575191333602008390764864076221354156063531326766625133526363434841802172250040040173219413545024197688163630406138581398575578005883058884948144089609681234302010636931011773730204285285277177206203452463216014296841144688118089277626167216092375458451274945868064985985187369521682773511696156109874484502267913407945260557545939006277915451817282321492054159626103389488013407343552671232935267332782884355742532707154682245253675151328286251204244867452210240276352695919499359755624909743741429477746074014940129910478696350053473816984462234256014999301344663806947895194449226059697634210477508981261724434070751956573824235614650555781334261771477926866596311814344690667861362658176774420012034812657323732592267419348507963952700731446596451737984382997093633203929501092197098821150840071002515979985007854138518437211995663983973464735870314648664718775747541891693575823943664751499290063941370838266911522261731876206199883843299356438195524207648363500343475640918779681874000779035446337812536907867741329743196715661017182899642731239065408231329491489010458427649960779949480770014330396515741113163148394266786177773658494203871647052470459714242838811486576463868089263970274575342842475913845448173174504579990734142418335229107972861027330642320894652400783903953160516910348568251665535430476382244200014690066622588171574427828538848363388886463932984092784022553359727957051801087728788807423582329009052894477749278245739961079332890084278396404305112324590882906111916897537662243922438404381192811978433677554321047693760888712520602063196443605580262157505267440322434634648226373897577681239703482315934532269323435950085654174863737632034532658495293001099890936665327440777973299835841614450083595003602223714937040205680274601053977901981875727058674271742593878593496881943950205063729253162045072751170035142492881003815621659905210192295265327797965914888731571937555106848925341212664600419485949920435660987644209957813678776708424047845282673632374556506967689333886406002618337466254438051625402055456881449484884769844991587780550912725840529170431135601706220226523181841849241774858059365415930659772867987710080686992564329207806568819837328797592734207967460411242221865637663255246585494420260083772380410631816899778435160745484035059681097129862760197492995827288191155265487503746968678297071387842889261277278551926978309138613658859993944154904483811674061634132627306719126449937624608085609982549242903380054337294770502157130212626547965801877486071138460115905530737885575455893677172718153275204825800816592438321984648242169436360296616889815732245266000221512915127938783167756044755926906228409474089764)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272977357804779610866909644329759098039833064308302109677437275802022927,6277844108440127772963568455576361935355900247516334830654,691536856231860154286297341609638661764160,22716853402798004572322498997695553,2080014540567569833150925644613477519569987,15254214270175963456093280316830838,231611567206080701406836335905310052460351717296012006030385411478394315388023,455783778066649628510499988,10304662544862787635142154567595157,6277862089297448260296610668641299272322144458466681271473,3070159005391055660314035795227,421298987663598076792041453955950750150046898891150870261834560800,6277844108440127772963568455635787893092649101007393764641,6277859094312764573053045571620541556128544677956423628250,2535609505025620494827547571677,51428270740467475090894016789820345237698913801470942327453180,208703562536970064027496585597684200957,7601944218530751717329731281094650475734100305488489985535]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1291156875479939970429593533538377104881353299092280011570670726693871007668929332105128686753998065823728220441983030215985255750553834443309007531846461321940916100711540180485667979923278610941830633757430257423444651756548283969630941884566277001980809701696843272712581901278969858217013786971234656600244501661018670363343859784753997336374129699658954742616238347078432572110727280786656175154188417710343580661439977592617110962425292761519404960150925022718793652447511118510797699099595435181493224038328107019174678884420436012548834247664510573274726263029570629975269699224013609792689561331205459474981295211405041187401930681498845203854209749611782717483654857303418362641622420319077371953776100326826472525334220824970958897237204993668157177719961967081730203290600584915163102594333848631243722717865150795787139507439987387822889066362214411833526339035009735307222484024986958733582578435946188151426561425473011854076370501761815868038716450931036896231632725566927314649003811496903196428811543965847801354064661230268193942675982553484532077780724835167825607989965968940568906784035026203614579381824829601643780066422861346634833110717425631931529632339358329390617474127219676705919936902045877371960419694292924294246509048864274020113996477824616837766458919970618930388071365075277823500716623790927213059738803798647539140634281813565707810286038333853700980664876148041314451123204473779202169375585832688221429514105059786832245284948375629640956010302169253917864686863534924986480554826434225723980171020006110993326475975950305276681166035565574390333007433009865855909816956225032919659828013975110470108406670719498700608451130091881898231190440851966885700679765028766897897018918487323093815750882396851234179838638367068121257396139292162237984447120953172028700986592246195466141881267251346509545315354098228093185147802444888296538678870925648640706382452542581943750696640126227643316902900419891162680184874765717255391630876105173845980873451987044775399647459877442949798201019767762307119520621191952813693483596839235795729702697022514619018802084510519172770148782486488366414672980095153797473610751619278986427335495474245508252625027390855252811134731983989968806588208979853759752840617758058591707134708457733157297295919525928701754514987164313610859987860339311163284068494456417061458220648565877693975377805880801541289170700412634427560605047915502425927195186309237281291032739935393971727567497277992609745134021269089660887266101156749298081932697856124886667698647778489362946770797740447059276146368101114252881153770453125411234346541826413038888527214353979879909811200011072775827665097939209449118392016513045995371006361158509667105454465644968619900538577861446201507392310209250392442470258337241873844570777365087084284538460088349790399241391319395297178791991205479838292265044561330557796534483708049)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338392143570284785591852487348869061999541933159981,14929656102436279525083733486220848,85080734083981415483323042964798682673,3801447146244126259,2505894113692605609086530795060,3783299521305122719464814523963,2535609505025620475031505647164,17850550900183403722107629693613630,28272896387461023120951701160316168497939513365073347198147617231206495821,231612230515220685951639614253703313280856935635670002892873707407755678955090,766338393035627316645722997299171823225646680664553048,36602375933722696136282,93547167009713169529491192930584578742920668886620,307104351286267039396542045,30507002317342044090799836296951390,137392484038057709976347226539920140232922506245731,19311171596153290128352622249686630,1383072381613012893774461878268643149297259,766338393793966996246985541232424530759253615966008942,37192960009647294953074,309520579377813059704206964,766338393749251162998702918020062892183293200892278390,180778902095102863249432230046055282296,3763488851832612072969928619641,766338392143570284785591852495812382835008665414383226,6277862089297447982601607975266596070255968888564060370555,6277862087468117826742222052767074123224758027462222132861,3451281297297488173944299458046407286372160330871690083763183673292415,6277844127074496667276260247684172127116093459756071368323,2387028900330870629520073471621,3451281297297488173944299458046407288157527446100894113435085702411910,766338393972394738565169457996203678722930261740074631,304682366927719370751424137,51428099080030156628776374579811428167820828293156422473365130,766338392143570284785591852490975646520843409860998797,766338392143570284785591852495811349799317343076988558,6277844127074496667276260247684178171154877699352394839698,730413220173310127437900654186947711910398179637900947,93547167118606850176479855650747131073529781270230,766340221473916705620222365898412011435801375366035165,766340221473916718912907991751520253715179807998588644,3451281305934902767467413713064553745809278290830916889644975174203137,766340221473726144171514352004461081897705484680836874,6277844125980333068195742660730943166442012691025767053068,51428099047101795059469811320802766701735367645026186235328269,6277844121593865527285374466689554905106298173974831281935,766338393749251162998702937828314807752233663275579153,29856974723799011426673701659522834,766340221474003849808031692986989098267981184585545493,766340221473949391337044384983676229292721498868266775,6277859094314727261877017507020563605912099056258434053912,6277844123421991579033602259559818674446072037503332628249,309522645683385090199992091,3451281297297488173944299458046407288887634764665248850260729251641116,2535592584787124941598879168285,2535592584787124941598073861918,766338394418273518954621632074386356129845094035339040,51428099059075878018717934175012101524508913746188574037751585,51428099044104254309159970003138733917161721638510055437219618,766340221473726144171514352004460048862011963319531484,766340221474003839174207726707662115037524702342789085,766340221473862260441515015744257871498612281445857247,766340221474003817906154126145058635335303897021822944,3109815400085126236027799713761,766340221473922166753848716229225349968416366990833635,766340221473835037852161340667180801530017739988940772,3451281297297488173944299458046407283857072215376387749922362632583142,3644650234838872560057064110056,6277844121594757584317234435545355158944936987574710712297,51428099017166952969728611944977008373303157679081962620729322,6277844108440127772963568455705123415625006934641790564331,766338392143570284785591852498230529622143103921928172,6277844118305486843290842738462055876525427720704075642861,3451292826878388188533904771990955513538099345457320476190135876499439,189993019497702957033119754780422088687563741008685260397812014544576209370352429321664496,6277865080625879702479609968789173652106760487021355841521,37635411622863194142708,1938474340558704874062212580944608443414520,1938474340558784110688535874320283033810939,15879459185294083261562702769874759899877095421,231611567206080701406836335905310052128200898257772247520283157070504484026367]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 952063362522142987341841919864404475415655581622060713450205333466657668014025608398795257910564158568876171233036003499540715292608452757501791112599327252259514284685753244377236827618017197681926862263659098346522713438280297379114291870896193433424406571546167663074567208867077280032872023603608631219393631658711217448270043269875319881594565607604031890613674735209978051286884689653359329196555286521534929156321415943552527345806444851884415975654905748148015481580142646425755189896107452206140278549346671967242861778149763519677832885108571915428308085865015878369403848689458694014925336066123655828823653901040858947577385975148516338158352110112761026179598717014226909973850862202239361149584600820095787418711113416446562287129291061449770311874620628890279970085273635844421973287389248243419362827826891878385151642226188426213821730307766284532771318987473400524997378363942268869115505019799666280797205808156380787402630049867500623150518398126574461471999490893545941648999383142284486816205746664184626342375163391290420203026261282786176431447034706260986141493787014742072359342312506423071666480417403211737090201283870915389497724040818179048245510489271286570904401562082621134296739729621180598994042306502186109802590372497187572110889520293108098080945944796092411593501603146353365027206175552608112074074642679818662165411607267996081315965132040131482849418025995997148566010013365850497879582676433812015396203386366235303985151895901345546123828616538716950982096573651666781475105733326160590434466422117483967447932084916455965279091401967478959459932524403863292973843596193369636788818752141539993611988316956381111672844373681867217161898143741323964036213104032668801648691867457589824562706487993626311935086963111371901197096060385536475685144165459313435263653566137479831790729118811014183492856702263243840995852005453323022209637807497340558132338977965685254285778550123776965693755222929100792983017378089186540409749047441345695864903102480393894505661486623806126033282563439291653559298609622475393672118143849306750785258959935696540748248632391145389616600807945025318323263232609542986944466282927724932091403149697074918404524183164143203926160261189007412664875411242023817074379615151311823795623886916879838526485493522491356969224774698850373366312047174898200094580518863701561280265392546313340883469133205279338246053394253277336897160851616511887169784234765132297631962642223296549667217256262464440271766263976703050210646479030414450793903451087680196573644348064596015017306984771076107023192138352090423483143922946880479115369374507183228454475894532716245909041116710618955705895869867990764468535655080359161541273001785256440744898366290718378654402526098956113205508323152192513538158665844592689361967943713253435646643808034373982192744683425629980246929774457047816311347936156384862671983291185461661909546819734383890139633357249614322065386360201603092140091369080326047794542005819094056076062576426505420297932014205720507872784748147451041450864555419184913480924091252989985577435419775388093956647763748902929898135930224329879614403343419108572025468357978230897534089)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [276875449727126210991503362,696981374102783342633197795423546388789251,766340952224838821563929086284876303862603001678903302,137755896600643538692232501479112379582781698324497,51428098936341526716117552787919297697606616864531723557681170,51428098936341526716117552788081576782686712815253020537665555,84416120145490741490026515558602422292,93547167205719136108240104715370459930692583012373,6277862087468117826742222215036282278194388001048739297302,4080405130438358051043994417175,25477162755274619536619973285165081,25476925070787076743554416095180826,421298987369323009234117799413559792488731711985148090729107404827,6277865081722050553748914157619851841482300538240043431964,30831520820225586465744796889036829,26861594252739836360735,3451281307543017900016337639544290334803135943941385220796350807291936,19554471391804572695708851207878694,25232407009138767390326226687408168,766338394418273518954621612266135030658554406656391209,37488324131624394471466,2535592584787124941607737538603,9817528113891979337012235748292652,4543804501661414830697761873639479,6277844125980333128102054994431428133920482495111312029753,5263574805029619586935805599109574319678208060,10170087252353705576895803241426407393648752712,25680461931753281730634,1219687659511482217378000322459243356403789,3451292826878388176574803810298904779099405872211522067511470213412945,1393946131070589073794198808270452634204247,766338393972432861488702567275896496361322632162687065,231612340943130960371461930847955739437406281100584610254039461016207892068481,93547167287386904169265333528580936359686814152862,1450538720593722585341195923847835506282048838314346420898456943798707797585173479303707965603,33507709397909322960942432741177508,6277844108440127772963568455556554894727370194113990637733,1283459994896361488455345308914361076947625401592048054516649720385284328323889307182076704947,25013759349364814001193996853616542222970877129321620740269939604142452326969209829562,421298987540998433522458118520949947048994417903961595294489884862,6277844121960668342219769715606250712061976485831156545727,1241472378270453909342583437268289255291072,124962523350801512203106679185605834969,2535609505025620475031505647862,2228554432411721424083051755902,22068024277871707647563658317740416,30830500685095894941901859529308545,93547390316616960958436810547419637718935039490510,93547167265608832686325271866924763323458941467107,2832481768008691151386056276453,1694941262115927677881571337973055465480022017112433318218809448773000938104381309476650039786,137395159474070925564132971386591693837576514746860,71786506460147886157128891323620047341,32026826679974988855790,10141789177232341224050741014641137,6277862087468117826742222052767074123224758020866494544371,6277844121960846791737500926471506321120107423989535455736,146231631844657984055707912519244233211,28272977357814422146471600560895760884042383307874200792546530895880141311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 125015667465381515566983200912046098779151143288228285300928048217962295094792588646649657658438309307906082388094201956867804528018452504189356230775007787147339091882179478102609525760272730616409663039752056038649559837067072289410309320575445919305400384376887035722738446162668213113522385514420380003116812710591976247415092549044887164098752952074794672181688325940072841883044725633524452662989698798788597481606697565588574064701563963109014205423149067587998108618074535061922169067899988113690252080263528590369331547680632118638808263411087680604252767281663462271963791783647991927786008791083342638850233833445821735496933588290225313950095050612213790287179664935941306433415357671931802334372030282888591291002392357773985571807035505823346833578928045417298556767895500777473966582922767133379504026711156667320014383297508075621810550254006154319582871998612001539089755496828856472529402318805730853880660934743603507918421105619290491123461093707516755281797393156224148477960477825413643489184304836288493783515751064390797004343335186043960200012084445343511859809482169209059286813331708062534744615489632190668964078012340746270165722991104220751566563355705238677506250336561261092006023120255059363949995391033180213812098341820187206775159158019173349186205610155158102781215782427352746456651619664665503820294555945421465980109175583902487103883039029477444869452762066115066782608377267855610160497529794907703083723335975864151402791242259537651862245456769810402311716688666278308395172459199093277710692801937248463969359553960008432427222780020677847955984083873597236382513859476431515988418575811645000583240799598630838979336794459310372138461152390397397214383487335941424934383680650610932215201266069002573778503553028477503861256215696896065239043053912546152126460603127888202295165112042205389248260681949523349126020438012626374947370238906902248214840961192984799125194173606348165618172781164607403067793400400057245211145471311423701213270834244968732952341992519261514072097565488083186711424631679946186078700044705500138352014107766701108005185354107524379636476403913260098758863558526637881563314471445146390354821310925833115261282162093515200224912736913374355315422525511815578488329607328557587534194667148126966013143493814463297442887357701684276179136181005920716607655000877893144208855813210021685360662230369466670435232596543968221674995198661572714926070985263822207917704188218654311358132366958019015804971548814990376865205325920876243757112378802393482951424086885978915957222449539957410092422226759716335851361041932276470481765386076596971544986958120843249336360305125685332915888532680156298483835770338996252807631210665172360028954245395525529438641281369850383269306187824930398330877855199173659552507838590592627729003833303185905875518695797411490528855425061289201566472751358651170154393299698955427965361317505635437457896509640245307502761393341552879584642271430406924260900283603969143636539158382660627125051066192)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421300193038654023570819342796946401013440960559728620584123218444,6277844120132363889954471548485870074013346666985931258381,811311594331290873386023293181641290889763,2816371211261462881306363336791920406562929804643708777718676524480613841670879782,10385792145795528820441601459141176,307601009933008605116981380630487571403758964272099893206226024552416234060504,766340586849135476897243902925668227932709720415910679,22068380863841272622072378266532635,6277844115747858977961762631605609837271307721352525789981,3451281306939729458668867415211480140244240956631973894050000187833124,68697714047903646891481162340115259156244784036647,3451291181373830828426709498940295872946106409994740387881795050126122,766340587027840890291611602260214216562121354204003115,766338393749251162998702937828314807752233665154628399,3070162632316232565382242417456,1206052627795651017177144372754804706827645651908259347961870420162347283757562278720353483575,6277844125979797714194707925111806511380832514638335064895,64937936960452133684742242890028661901160483192694108437612669674496805021310834590778459195636358087264996440907,20771713123203782833533463510825804,3451281297297488173944299458046407285236345405157045031958995502512973,13471261718412845546559947063283918494025333584,2535592585820304750312342207313,421299791304286646358464288273897306743783039623777106233397197658,206045106367028051050785667652329978717,206047540632656930526934069142046423904,680643163324260101222610276660983555013474,421298987663598076791729227189617709221019152593460725069178059619,37193104124863022021477,1257898209957602933970867895155,6277844125979976120156296170096938799635788936341670476665,3763492480381408793662777604987,78433376566199279135784717488564517757,766338393972411078100307644074571348771218757875776382,766338392143570284785591852482513018119468044901956479,277152800152191964793673475789429554048,304674987437328797353294722,210376410432491508506508163,10304702158945668765400359257488261,1383056427469321503771954698112347306474376,83086161774980118500204480830461361033,299840464570199673311902604,299844892221182308707515278,696982703574187849833224090367023396141969,206050461299632601927762212785572494228,83315585009168182858729236280343202403780368776089,2535573241531253212178801408922,3451291181373512066358129922383251417716235229209445770427862436559772,139587412920971526744002568364074438639161967623072,824311923257338292225871800024818076491254645564345997474186786335191867699780783308767567252769299479464,3070196483124643542324197964713,34805823226623844278386078392499114,51428099044106812650649145436225560606534632810687022791244715,2535573237251032049355504532397,421300393906053240920762351036742702549216849993505713476628069371,51428099080026502874683047322515918941231779599629270538730492,85080409565416877167049689899015126015]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 52884262825483521617213245266011977790428046045096486287542068827770277693496281743603318174706980392725863285964160062414586317171115887997380594606506977022446956733536815496062307213505910455170986697637276500767155648778327767073316101614520757228183319925220155997335012448463780517448303788142317367970454021654489049058281395123255107707596045498452025460712085160555957199661473413982313439113548571598811764747519042297835628553038439443078911309974024178576614907693656840700100483540113577721870270008090621995207624901595993475630312628390442184405019427380931240287094339268855763976495095281107275218954302916621218981288931903797189987557584970293161128541363413675569210215882597419605918295890685021859841939013882048265241892793146752390339258002685708567900485331186888070620229684555463092662064406085293650136800531840098333457628426125533270816921828686620365812808171750641532442641328283175530540707119880940409873144190505687801209106235690827392942526389435185922916516096331171911951790639401351685164404386182748302363213017618835792619679120095203468751069954055138606600705080479036445640256281200990992952758626788943844296485856265698307059219421586389608268888555055365976477541712593411884426129982015279051975117706873821706601970637889399586546424838612476548502295874830482871820127581044026300107338701077459003698850740226097953145040558329840898701436088336634239955162389065851806260392051502967038019947939811584867935384352678912228979314729565198623361830990164846141857609590435678990132268436048437264309085783671595141740926758091394366740048512268371759450467884061702860389131108810925894714903413387985957040903155674721740230786439263774566001043844598998472986656251672495862519916104437102703590872441183748424640937753755499931728599718682785174610828887428275532305626180887311857658935882290801824385705555779087401977169492621772248467070839844725066337040873886751024787268627642516732603519076444988252005712937220949642273094163373723395156356362100914525614828592132092480807602725339742205376083919858225298744943326898633281705005286734527887514721295734808079166983331456967260885172204860971764981894782026741466310682352700889570317147953671161889617063823977644527963094522217803077759237914287168139061530439134220322665293295384830476634851930173058751123005839125635216685968765712202213641641797576145492644370183710342901141033110164934915093914011529993152000877791520694689674773391452312571815319924238612893863912020429422937133809317681062936748091006111985161435128025990955175842259671223820717534252773132261010849127440649376969211811596061037172206280018795354036281904693149852689756343945993856210369330480287306830893721476782497943200210904844871364789956155229498116739547644063549343145634888192302272456815300804727377051290727281818829438139088755274738982991364467331811411860137150772821363596928948982808380703254354418619195338187031642994183354692005892515543417941646267903176639940396952)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [696981374021673524558879597248357961186391,21614088787969788127084938516675384136345773016824266165425188245973342501523677592749,3451292826878388182559286836845676747147462644634076228995837314088112,421298987737169836471321642646388506483598295521979446977415756977,93547167205719136108240102297370832415478742105266,1393966071031780985347708603851863613684972,6277844108440127772963568455556554894727172035730386337036,421298987737148877440868661182820113310955161454016848302123138320,421298986486509786858434992448604583514733413865705734746957823301,766338392143570284785591852482513017632936343802690945,3451281307542797211677889293683214004271807242503849765035559945125251,3451281305935589400301163358116830390495469028511393409316980146978183,380875691403497760033459894581298378752131482019845448360041625940648831860105,6277844108440127772963568455576361935356026385712650501536,766338394239867557366376627133847661145804235680464316,766338392143570284785591852482513018119470243925409241,766340952224544809622973453846876407003462417658101244,6277844120132363889954471386216675215752533294390709272063]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1277171652406498788973821026033245552345963165025699635279099334360304005716709559511351188957241530161810298378114141641249325322358836300249671845784128659560476009722980806499289114047622644259014888843327828267582992849926016434680023465418118479789737648629810713134381251202033596995564637329482349448098569095263326564818938512947116253404704913565395738947442574923412178222565134546073440656438379826850695112349662072142672491554223209792242868450944353612036666520759090389687856545363564451044550988615889841598334903580343872418710994771343530876282125316807247086315829638187461956809830863600003477480538721744216465953553845298315547669812885597444455178956950754232633411511058609350190385035265896471538052649366499080780995075956228591229891408272883411919172355489987651249905435241579357040696776661702880053032301196215628905343561469681373425779588472978817579526410625031054255383951759741522108521218386535127301143496582727339165020238234489900683139985901594068441217105964109833276710149483964288521529676163185111085922461754594258994691257415503425780021452858233463815510485058966832990865767386758943437829329317756855908579162128184249823705738110302735145581206115328582552381629275040865615222789017641088949847623923959894575870656844336371052414995964182956421560795789607665473535108532934186489750071531392002723776351947259411057168763481875850411265029074189725721952389948928944850090986889113799506693134783358853582472674015171799299740927500356590400504199739352311499239131887121814575236626825159630542247829850304327661966545718665003725511435998935917704768417450086012283383043248646322142284525480456114020808144753524987441809994528096670742088933133064428647148614683409843833436811948810789056271055743342246337057181161106723710612485318500756600947454506054402786712548761893041598100275828562916270528718462486002535387354118432259377539038126613970390396489402900680447649263859549100191446362918891417155546050630138860593998239158832561705425032830794918408067998571427288471943582351995444706502607534293034338788424236842220569972227034190028356945834207645815384012276994463576821392238564161648104427184291003573474204100631275031724661265904052034282365249520208809921571365567453506214906537404679905907084695698852733284422376598928927210712370879646247645346170196432846496623688250953250751952746925119467164526727713367791530258772740458009030990562051225580190592410143389896711276188039058416944859497111841411164691372070716443580438230980249528818338695383518283340608234658660747113242060360405708292277479894773877514389499790369048337641466061106747684311498746192616899525082134654293363548540286385203180963582855916305736405396101181082267194253296796805792704557058553439828319838122242299890856217163774233559904931096676212383775954555729257085496633303502557)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51428098936341526716117552789136242273821731025824439205838567,236630168525242201011784164345737690856,1911609144309518004045992214249,6277844120133077606362280953465077434971693958364141567722,51428099071049595111836888748004229370531520634751769223479019,51428099071051057683909989180392343849078714004892777443081964,51428099071051056613474219650922433055364236917771425156021997,51428099065063284405329510395041936295725625386241069527449326,6277844124518474482825393251893253964410730609306682932975,766338392143570284785591852505482756356144193166786288,6277844124518742091767775619370952393030002389644754697970,766338392143570284785591852505485265131451586449358579,6277865080625522776213582257441979791888106975432835710708,6277865080625523004886656060600981649239861577773790117621,766338392143570284785591852505484379687736048390881015,6277844125249492910433227078472794811896919206866003541752,6277844120133077541024743272356538037530975688460641091322,766338392143570284785591852505482756356216775161790203,236617350042369066378617313218505359102,231611567677940658580913878404243091358299184889961397186785728470301280157439,51428099071038267983531179882714441699292167443085482614701825,51428099068055344078370105364946892900215744901938924587007746,6277844120132363900844836680210962648304269711585580564227,51428270740482822686785213163157560287313381395867339409178372,6277844108440127772964897764889965450433817398612160528133,3451292826878265579911169530335091804733621032546847681702531541352198,51428099065049033872297610537179615278877176884790072215748359,51428270740467475090894016789820473993134553810069532773826312,36602447894566155894537,421298987540989452960049056669043559905018242373117365386280288010,421298987540881685481862025520575895201820698778048298394878099212,51428270746473883585824349730032739319326398251031930351763213,6277844120132363900844836680210962648304269784167575568142,6277844108440127772964897764889954569806274848401451794192,20608730808378838057186634822500113,37193104116044648726291,51428270740481361185147882260239356602480074817037324770983700,6277865080623471080431398533913632078354614122597140250389,6277844120132363889954471386216675215752533355977588457238,51428098993213305394209070301632147898808004831422339421585176,51428099092002778041791131285736014323477247888178399971524377,421300393955114038623707453337542244932225884042772391184574562074,28272923437918074664638702540761114164233156197990628923045925453466844955,6277844124517983866431025578184140178608732345353551363868,421298987442909738344632191512180833107460116277492937199695281949,421298987589921543520410512413025165489770946236057508157620862750,37488324131594597613343,766340221474003817906154126145058635335303911249395488,3451291181373438494601739868208869740336544985054589575486071489019681,6277844120132363889954471386216661917420727379510695444258,421298987442915724289071167188410253616086462583246573889669414691,6277844121593865527285374304420367302023733973234388188965,3451281304529592111495574398337608069997969213548072262396443152924473,6277865080624764550876832216255167577466836931141632376634,421300393905909555944603785542209322971565305440655696881440440124,421298987442909735421628851512837315591551054289670384309176745789,28272990837785948039118282716939553223194400673407911069196647133993615172,6277844120132363889954471548485870074013346666985931259717,33426609495446348273482194546900806,3451292826878510788188867572687060517913114556386868637391771983003467,51428099071049594978032417556820490521317210998861600187596621,6277844123056972959832688851413247267861109402310868320079,33832029830380085592453927398391636,167502849421877297529724933387333320542,3525793483219752968948071677795,421298987737148870132379203623956990054027364087089120952949555048,189993019497702957033119754780422088687563741008685261060397434708619341622185469517315945,6277844121594757584317234435545355155993439705877051752301,2773092081736095763897082101615,766338393704649672601641671736990422602241371520483184,24340010744287881575528233089515377,51428099089007430436081445754877562262452003298316641940389746,25560134975303300302390095514910656915462180572387761708926758126511270491224759910268,766338392143570284785754121690671086388185247178932097,3109858921414632362676747091842,6277844120133389860351203348069182258339460786677328789380,167494411364974015908681362609793712005,118121419219191254678193659656296698633305792450654022900585313754157696205422024997057556876507004808,118121419219191254678193659656296698633305792450654022900585466217938284129882371995205285983744999305,75109819798906501370605069948630646666,277154422952952320513886767148967280523,10385851600773387999962795708039055,1219692976910480946980554432481774604697494,147223221166461305807756881439795496438923415244803110872700498747349107399025225094021015,93547345715126563897190527475982894261603092348824,766338392143570284785591852487348869062014939659354009,6277844115748661832012828640238049685206714315504956620699,853412747070672614192418666763814677904878600017504561873840821576436368275569088816410084488949458059174,421300193038776756460620196951091229234532925532360171086281555881,3451281303524495701078928299751615259595519634252136039974187455365036,11419206704399333845571387917063681549491912626,93547434918107358019683093618855984855067102396351,3451287890364323771363498776848232003073991024145618845840870792347588,51428099032134191371438859921484683594363888683559636533362630,28272896440118173340559786673720157830362425477091542171326496373426503626,304685908990675565065715659,3451292826877995809812336039369432247076208206264566573457285800411095,3451281297297488173944299458046407288075882752087606540317929152593880,942937483754442612596701745700450940457942782319312863,3451281307542895300373066896559214645113637230871278759615403325276128,421298987590038286809921885950907942512606298830594042618440990689,430395450176852902573916132,20771099040864735159014079518523366,33507808469375222360948313726894057,421298986486509786858434992449270089918840180707300943545490653166,421299791304142958823250468196125537291246656333021327450835894255,518440216194744494354053654666164429669239815684628223535166847166497336484175882759134726059051316336796296184119295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 804200105016489370587452698570633464488842087466209286203071844512498958001133536275286622475518418645843384380856356079601578683522925093822271515844819154293447985050751461134540024875712943016682047758652364933329802603233776506655202696833939428733145271567816538275357668523869948341075448713365865655002248573118268796113542736130587661644279846737161756924615141515151201174000043254391456368894903186663008939731967103193532414321883004397061993856595714341117160795278513037414262948499806452904071283123654865327530854907532695872660595966914675420149474618539711355001415633086614283301394752261299483663054582440795565207121555453259801394162230754276322555988840861842582565383786283003353057595542660972359311292716539801665602045708315262639724099228201887067259885520704019926218053356514982055531240973754533547844743238438158557347914909565964118514269383936442110069800196239299583804352467885306062798913442207391132047452689110437638558909648474058652705849555222952621570542754242573655881766998404395760002150887147284960771573150700116789047682997910677261445840992214534247078229131182217752371748472165219422029781945210736636351619345148275423704551680378041136177107662032481487736564352504552166718626652798114757199855854851751642082255982457367395485587673609315185577740895405520083356656552078295118106218014640714846612613119252205830435138080036155034295770358272359913055355617890703700316174012558724338295204561891275145198747101787313820123609451010205686403951361235798224088757620674373416295573643553669205837936429275394322219864680290379860450648292132218485884233354136593432099226486510952572809620971627666408068575537684314822365999795212913559485970691739129068122255801346806566925722568959508211154624601187464204159106121243888721160812500002109094817398168082082176425641039168398836034852941396510777598475825687633465386820942564039249963222233806086799727781347575582884530711790361661617322646459399291371373675110985487279909558978419006077925005882654240448535437048930473647916172923571238651499204306265658494966241225903863251983265744117498876837056633267519621997236331268371213842520940682777043221115604313448274322921472766997886317235307608490616189635336480131192209070772286112483014622296296652161779433242898858798329356604253170157782875319322860624573688024608303176371405370192602922913220655730595789422769165240093875368611333187852259948616779498935597054364453781543262798447646184750253108888349078077709382643909582551886205179972875911500438915033318051428537387177016765323715978960559801946621608003923175928368424328556349435599639356037991873011073078408919867363196561305258136417614559531401141176094264969462390145752298824082720122345079894914938987839799788677629936434920964550524852623921488356889312926066972799758296704578914198884625995482590060038941379805227681970177335898063757047234784638137363457318299990838649578540837783371714354167502837507224737592081637216492887079216555815048333305113470747599628534256818370536063546883486977533518565050239745663501495473040753989025276822967787877505566738961226707411587529760398168620137873373844357461767599931698698600756620250684130586792142515855271840449245)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3451281305935859155443354601868168283334380429599674885689875149733924,1350389320244970836029757422490080900857895,36602375751213969358889,766338393035725321290628496122808799103420048071868462,421298987148640650886345345122586920004460148004818195004127592502,6277844121593865527285374304420370928801192896286749507640,766338393704649672601641671736990422602234779014119482,421299791304142958823250457306424938325468190037834583173767217212,658865096222756302694351978165274835468350,766340221474003841832663718277493860845138822903480383,51428221700625880353859972102429231064973591876649504464552001,2248750719652197798563541231796872172814406,299847253152301326013743176,3451281304529616703269091428124303394007166116902638457866561775321163,51428270740467475090894016789820473997970257088528049472651342,19064335866923518721503144763969515571378506195615473040424890313273296390376511225951,51428270740467475090894016789820473983462999408917947132330087,51428270752460193801715333715321323280343982726043865628655727,51428098936341526716117552788243816251264600491110774807052402,93547390316616960958436810547419439558351338193013,7601860399583055775830888971120965099266195759194022658168,1350361405807962814684214410199055008252029,6277844123422169848865627818255358054127337236859266646142,6277844115382483568629036902054699509424613539889268244608,3451287890364299251434844922626498269521556619198680621709548967968904,3451281304327964723208423526731024941153876150729586930179033571704970,85080409565396324542186084122765836429,2971342616788521791478338830478,1050912923485602938009395338411116907872406,1050912923485602944054172082509839658533015,28272896445054687012523405530980556317932391147691696773819773000867037336,1241498962830369561715398780479360023380125,11062411117436453475614720516846206233365954726,6277844108440127772964897764889954569806274848401451794599,83315585216073159013860621445285142908317510353066,51428099032124324986507030925196247633019004234177644112265401,421300393906005338742874175019016073693055722371614800243269714106,421300394004153907623652013795912280312598458378474921297574281404,9817805463237434825662885582913725,766338393035627316645722977490918874422852087986307262,127329805635254106224525216455045123180689931547685211168877655739935546030749620643446984,28272896387461023120951701160316168531172160717655911215069836685385416937,28272896387461023120951701160806790373382965691127697578376270602335699197,418684798909101084380213223857675788131432355973865505474265103338319082951131401143849849591106335908676416528007424,1897361958552213105924803263736299950959512294187313202022142591626401600649314596,3083080195421512467658560741207215822536789492267226544163872595982765760409518395,51428099044106812650649145436225560606534632432382428761702716,1764284533424328274491119767353972222855383508615815152035772635787939333463840170318768947519,6277844108440127772964897764889965450433817398612160528704,3451287890364299251434844922626498268710250286793926403451506360336773,421299791304142958823250457306423315722756479052490780627392283074,1043085768978206751110640303305909827485769586382482808049862997412875485707165285983665799651,25949029330297571244124868668933948766686288851413667080564083804893149976832731479009979984186458154576046986061031041417727]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1855994709128710188481625960995111153237965206574469526167728575643536696330919029099044826238373685279409576276768564162892775468050050088520074520745450165796361994642051195228029299841692553075632233756526205806162522361058896529225749261747328394440271233488399350057766681970646516169693866736865166743195971786832355336910618825663724798375049055334177159066087095410442836708152372851493199609919851394673491992812128061385429630183251672925760984138741081590100547264881635015360256433501449303187809912745949777265362448839302464982919145366451416908358521060656492437496431121240776857333432739291654038917938914304327212688308660035704080797904124042687041844787597957305825822759637559245292422874025004324443859362671664494102616477581443667193471196208123302044462193839735629493940780194730963503079326352595664313380374433055369596322634774031353723984908941062161856311526439610877377408423474727356858730026968946813519381285099994198692175559102486859373206634496199857647008834917697764689749388641380658661933016350456098161098693814889595824379777544380954880102951697797174378955166014043831650627246478763442425566334428213280574777169000396347462314247592041435199732874543328328581294469489989625023093780389354899562925395053826585013162106785394056193538673071293890941397971343156822939816012685519787717183193890884058094965232870088015309607763843543784222391644048972399907692107329681555591425283398234867397265014773503959160851582016018916853017444403111981919040008911607514217748451331446953960275007097057309446843807606417440556433513490562440178521181175635363995437113226420772226956737221386067528383513396322946616730580720478638715518845907257253463693080788031320402693931414185653861014872868444950502887796731471603900360814431156253578329598310004101704929755168717774030930022751036634980242133468981595602171870298520549578629808033113976157123686573588834576741291082077249718077645002374171194807826925434356123747416011318148636772348433548666529759693253652722064687643026600263157190686506362352742722408529697842859954459687236026989958386286660232722471815440482492764411864299400086883307286476101445124826924512417961801914630821760703634681704222254257412882620538194476434012551153711871569659805088302876378211923262534616870910082075511902012427538585159764577297226063187900667969995684561963251066272824827118529352678382184227062047630288566600479976571259935904981928137732444315259499264378471005655732676523031840823436490422468149534101107251462407859246801527275550145695537997813258649003132034478624978657638885579530036658814875191920864114814661678024278785884173377291670190808707998094499158595743986738986055975954837712533903701880565411211978271954533697524974053669113081196308467533216599744064396262268544280023407731949126175944496499821012562097084403100802577632653610810506538213560907625568130126651120210765592992943286624819826293477293)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277856101157411319363869090473999317328986956253937550136,6277856101157411319363869090473999317329401287419655635886,766338393570845201410457932887776112966414963152667585,127330048876489976455173522083314281998375206959244857386155017951908109402054489650906060,4697649649035078097226421208833254959417267871252118426759456048466260955855869843832843961588578376819393523,231611567677887996006591738109792717405508126192757843559908517978027976999928,3451281297297488173944299458149861107369823619832582877934725472109567]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 10326312203421282206814996531906921783231056920587353915618970996561576146684804012980817752620314511811340259630483084616625092200986560311896241322449714935721303415709507415178551639098015752688192794731043855718139356994461177203481241634921558523019074378965765488617209646401217914258739647732559705662030264197463631825288807007818367939222811844613604611071386665417714244755168662278617470475880909977303899667538230541648766113958754459478611568005651122189333662794045285395193668662853929813650031616164250061485323137327210058089684771937689057090076521130525014890514147578842667360842069612548446652368178927352203910421726107059516209361758258073052547606427672920853846849692091833025697660827981988754195912318523252816197774621508333803086042940693615686567113501049590851381168407542493759243542459740641150592870180429763598622345005248592053665960695068442665434573579039945295584477690855737547096552561219517913789461660596946943724700969920777868512403104515544660630950005352635710763717151754033605298269170430649954519608954747522893304754982926747654598495761920120647579911182440689048531886248719548018261548478087585069538411954178745020257989827370648386102771627265300100811228080678693660665111630834799694605020309044930166170056789167735881310748125947979656276826200670699969954696357200612541593922456158726726721648779548741036769777194887848849479281582121247818044643122465970379123895348881911584700483862290073356407289359728288395599984233286577371858802001642096786505427878746536943762902918020657171167999365260830369089740349803954182907967804135240279696172475036540007053467407209761519403657469303578067272520422141188296031084501561871716664283132467156301170867736765474842797533802542038293878119454715913726165504050854605709747705052370306563676393729230092791593429815554732178602262060633079418173012641767734692023210471404247982947434608440589313035788326218886584694719243838818374133729772906790635857686660846319748267526299076215292888679689081927146915421723736141513143775062586631568379295284025587588653593343901473399446253753035302059754883577289391368942340999241322487918619160310085691904589151648453673085263563020785213004849345442425734317426840234122361748149949222639169231203443097730446130785685276681665957076696350717931537235816555736412770356759952737691671939948372802214006837078848849333955425569082954640207614925609110858413136624809625796608712065296515912497115744097100900432361824209706833636162594165701781954544707837993154188131359403170848985058279109219295324360669476425897593641685550278861599085738547892539920766140419242946233494008248018750392619821447279708426890693567786337615261949697000376735407664709371719591290391371308351491125)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277865080623471080431398533913632078354614122582912680995,51428098936341526716133887007849431020572388953646485927773337,766338393570845201410457932887777736297916644195714203,766339856098316811445784801083251869791052539099890954,51428270752460192374440417090455242888379219558757090897347938,766338392143570284785754121690667987281109069063898468,51428270752460193757113843318260076997272546180558011315439075,49820596918755162239567039369369302227167615419704240159540714,13884958822738281428434852444966443709523536319737274273588019593757518920606768536917250088158712,149212514112124879147571282831755585480544772068395445545707875662695159374079189207795199]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 752918536293728386335043070582597830289482901322617363439325407585383963998704997575645434204674534063367403556515002435631462450510419043056415110182246327834455590741514746236648730888914435668441487930705550485169107660412631447794862192002121722888450585438370651005686307418595210902896439280056220132686367226449255184580008441076005372891549513731982314691563164814790152109476626394393435799908659706917446425927489878611727808982880516991599130495998557317506309282763422584157105746007203199203783441443144844398079453051243354776840853115984699853285414521371161570029805077209791044289449559875347479114167245441934386218036354984810061263167925836316392809046381114702504048742800374530622767502793346705226827950796703399932590043499362888417268850976118871920146404010954669823752496607417397153554311482587201735734578358896484034229370422547623795514119757321475626101180451832040843043526843766693765447036208740925951760464522412114538112502251743629883784166791530219290826573057605063489651673196749337474718089865360986017518614040689894584906426990004566547530697289643959494130445006943831777899126685026961771288752544566684891590766134387354468062081089240024075138513397525555122321780478225905059129956326066210047044005048502975967614781374362186895815367199132799972475192016116439221197801923381910208666998414606689990998542370539389000919504484965273855196280309892641513535424410481046992492808513736274620780957869564472340866803734092165590455701635816965888817134436056215782357570543445075870833458915418649320689150143591384901264684910612989145094509067066473168750578599667853211069745315721393942386222617718301583395891609929028711969121155017437926911962437140423082276966127441986651997801315045185438739367784413007893862278405289335083828437896368053482284988242295919047478174883536086643214222759883895725876451855155318701916558692713177181246101913511115144531133640869294608260953147196575681964077122723063100227770607594839635883073111117094661339220122705366612149243892519099545848963853672849592015661412027917562654145611728199217212381246220283941955275117081843114684072103677346098249974632248020721329260650629131202737300321377217699567684277760077094107841396681496964511170589871810883769248973770945953267409304826492941894644213872400731708659819771963248784790920796347737783854860260905700183943805416170978085014244157808118574130918748529354345727104735908292963361061673855955288235773195966175166918438597164853065346979637344633242274580681300469948991282956974311914204169521225120522924297644372261960358348408727899230352206359522794008926367078151541695778268903976534098294361386400239464939803629619019685895638561041763977441119761912190182161878638038453903512503389391248)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [30830500685095894527553097061287659,231611567206080701406836335905310052607364334928036559445695772168785467590502,766339856098316811445784801083251869791052539100579726,766338392143570284785591852495811349799306324606338959,28272950397864339467754249606156273817274370359273425639718457652254820351]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7158222542118863086398899886159892235725147766206670140031947040312309432039051139906862258037758776749757350040241440170180501083073718276461130323284172469432339104274100528601492983623818122516957160605945895589805971871537714897217801368712679271511091920145550890727734800158535115732325076342514013207714923075862825553222572378781092434468489302836572418867258848768025441272898974162447320373404700827772750049194906882389151455685011167868464185852828252924739973451376165110362420403563790682692420116476806000360378882589328894229347775494181766256425864824938971438132791132098920738356484722283367384410588606244497130436768105379037380569421567549781852154226171155727054693980626393822683345714480313316381142061411319619814663067400986652408217257643609610233349472484090853612727711526361039399914149999855138333734109031119349862270726021860496895248289253707466913748935200706998302293192016349463241509895047371741702358263370147783218620402937576418120128237012462552341986426941681616987152047555284823324234081301731774237517888597968897633523148493872984491557016668234646501594954714511663466435250981652380934493303440151643284789692418329520955377156711910243011625054305191769142675822982722073904225062385821259529742218448430147572777816570394387246381003789827037444588576356669602473029381395326448316178889703221702774231522985244296806315403940649486096859763418168973196787400491655156858354342981558349195678432773311599405062046503322102642629452148439008867795807329517866385387741967319535838936612292360070489622869108242950172188912903933614039889355612586998111572161375640210151411465985955787359890539429878096569657195287631194739574959950445819955225819547182397026568072196008308486664036211037973420810443756107342684997354256260937347013168266048061231459744535424805533874700178162539216950980079228608675325309006984890734792921961451620388133259697950439113990390002455611079829230227027709269064902316036982793695414814850648803223373518524035861905718180929144204103659868380106751583251191670223700888150594796444121495545507918756711755128150897545876121829761544415950353354822334371237266070305532026405772104197992606391897106087948206432321894110295610749695711029570343514090994945141910480340106587181152755629814204845764835331408489455664350393408500604527815246149383079501297380846970495852604818177720058008779947790869379242103978443436651147225879336501913939783225079742360189026026456733390215087968461707186275659883574501678920784354793106090289908472680813288203508322788350419096239145677366869340507990966932583888208780367742004679905630147621190077735109185859568586988791405478077947694816366514262656124397558535799753906665852481796814658457993779196651501)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [742369033425291505030236953018425843637253067898112023,766339856098485594823009874915542176390170817211386104,51428099032132729735997057827382741060316862764656394407135553,3451281303725362956611302084194348557518156733608313402653692110850373,766339856098316811445784801083251869791169088407194060,28272950397864540335009781979940716562535913004664027779562574695415728614,51428098936341526716117552789136262082076599641267281562323431,231611567637448076005865772431115532946328989508333909839253243748543382440424,70000301059592208701242100500424637471389353735821810292447509645413874987465351011973888956256897521,8544958625438987846756602640483102680797435699032049518465055648935605146593172161390364970076670,34805169526574400144995060764166655]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 8193336416066107343705379119270856960187501265047484590704458820473226091103679666659499509267838058105815226567924087984337809453965558948636465259736534386368349511303486900985311924173677300792228779897955662815365016251046808426707625627755571079471114421626856850845315607202989639146204330226205193191642196406296582103800575155553649190692823795897080915919690576003024981162456975882427825550774544727939612105490911118557698260142905220979523498417871815628972349926618141344647756105117189322448492999187785767832534328884937051155737172069769879298202257057735145754553776519691378394042905262911251920054006797074742422683031290798833647870269623510081626998044650684553202243678935036404371938182558963600390589923812394769057805953027246057619710284723129579794219733162897292364314392293593312350855536238316605924469730103675016508129227203648907494656563996818339329865658025660962618445273685390746871365610482515667488993835449507673104402755966265419719955451243688471515779164641976142908363561787655921705514208449659608446962179805099830338562318182248857663194692288496908408007967645527736645423306446516628896105470656490818549058662754044446900551528570515660953756152811939906705858680508182530858042170565405783419226280195214633387128685354380691843886405127079143773998962066558962988782031564494797130510464629341427814261462599110995394186894862454747605426781604180450603358868954497680463320435037572229132121908346047334561040543385703401571511398940334760731779821651465812949425574820791645824129032780168180542195472720006576640091728988667202039313441047943250098321994089985436010161463258987839269272814482841306867432503091425448644038270463503710248868746835465098083403615537558546090379922623002408401790035613224305579707598656105075970954423459420399315740282429632396763213410843925544133858790797306825442235245598328588696528827898643197216837052693360894312627308042966559443013558645508179082923520155830420520916040532713288761112142923253916522038799375432145356535536319350351953382967791768868561329380588556460250565564358633396864530606782912044530508040447071616466379171639195561858479012796750904040979395585645442007728855115806459167389206011576580577028242711771632263938437063662169448881661669507547186728144410009407843292551038765607408564062898053583364332949585175111863613190604272662130314096034646925246880760687983251764855492868944524946198046938556313396968517110365325443043385269759602299002540299577350954472952513283611520329397391349290110121404797287031555277252696783733070591827073629305717147780492606704965905401503887764998318688912418724588223632077175045371954697756349679605196229007336159161420028881975484713827515033578382037657777368918777571101620995409046039610432699179019119451312478168948064)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93547345715126563897190527475982894261603093170886,3451281307542699119985903341712757598600707649335823834695567983135635,766339856098316811445784801083251869791171287429467080,8544958627428523633417971136426733113231369831585032243316734401135087632768292848615242261646314,3451287890364421946868220195329641939021755973865354941511525950245887]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 15850517865230942534770880669781966676670948784013741115710830114533908595769662522961451420736445329999173031207731795722960319454012048492041004823087964676625852250594179403819528978350122117863924017618173588112872990041127395693740659209661908142822655899353974756159396091809672898071931321628269970179702709833416412916091336436066343383059750049278530647739667061974236781994856998432986735181135110150514452399817476505515451884108222587289217408605517072807944304307328254961511792762425933095271379755691490204249147436299746031590266862082466765549203504750655376160633121476742264799785695963170923263224031025051567494259893027794350051748925762316721805913094818258311368760030859427741472394503574693870324338759104198112214320040105551897063608241519114146871412699430950217689134943106400584571509991565364512747098941381838780292027992027548210973753468568082662934214176485942385566671876888552186223353732217713337706230282522485692028105726114371887737519026099900101831634375944132275057087749751727235940517062926952706245232020873579678838936216601434349381636225752726742136062134198797882562138250888092424685767895501712643636504256154029838977735496620877740028846934773768589860789183984610870780833345136830940776019438921314709031405960508377491573796006893239738951898179311307603670397872288482496418703385741781974948562392603675430033872964374050311343708507983562025108462764396088345910127049220388808414729456155206084408255063503153670613963130129385662895996282009081006415220006287759574375309942549061870092409450028940642739064930582377905889072160801018445503391634883079994092021543254922279364327374013227150961390830765548648886910313485001753243553834901614825211459586532499702013746718900488044010119230500404372319099456194340727055854266332014234091185900566655811921788558130712108997895345915033412208493547430256799772650850794857530663300859206289119439001228213044860701624197693016600436452189623150497846744549488356802949395311885865477467686857898433411142111972392982972691677354337373762853884372001610616009810487771728745976867778139962052275318810767027964939345585515146090795935196851812744195313386873985252369280500391195660375308502482660558887597316336246935104480666486317642905279967249689433345243159718503207929670713785414148007533925174343953737696411099099314471507471618913578011612917837009750507608171631733192149281989601722705051499724868002571840619508033572979218609399103132488608111925772814933203639492253780434282250690662937248480568674475902620614441565070624662546375302912504540867048432971149025246356661055598278928294623893709133383987764682548976559751688792323669447299331292376470321716878387701686025932199330202651709)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [766339856098425705126431789745972622459262826005187675,766339856098316811445784801083251869791052536147135920,83086567383549647795743501768631700914,573443560673162106220614534411303114415289372655342233788702144213527142872650701173221685698289346596297,52380444019401474212766769624225452318411497354317358392488244310446255740332014547696331785847614999710590579770669509300031924543912838622820734094823,2582555277457485421798972670315259268085085770628589499256048695969498216393434981125142222204143538794750853951084842495]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4476758499272650300036696042478905905481660820304675425488201918621683672906637489956628361028360178094343848610804719148430163410764873112918443212832188529741297822633423969926655312046772481583405980234912217110660242205087989674126948323909663696286650868536755173089825226427308745762715289003170386447078142827802600052001452334068555542740569657817275070301548066341466958266348329136662817102023310825554815101998471233674593341788233349077712191547930964315405574485553893906966515534535814016165551978028193803464942219209086152709237394931304133321910353739598462138997026242117604629243529677053504847169580142065864095652223024956527929620761039494162447210109838496402482190935895146797275059742513883902133548125317183074487464244219173506710577606962704075020911942157357379217010337973050271705261143342147951433387164171744729533094366033936318176380892415139452184519092423334443557163518236451737474426820521648028480653061296788832305085835391445520461559757351169794831287413300196961091916187067271670885544978067274780332081194469531616535744091328540948071634664631456742811304373921655216281200454056019613203269929774323312690831089309733019075968986332103133466685311620900747915814561720561550522384411587167378421293276587684663850751303198266439818153865714614191342329291043863777842310950389865654021359165306963584725523525112698245835353811046612534434068331971951713412600463193448304194775150818447754793082237608851015125575233015096682163323179591336226264821335117451710311851946857653338092452983113005368806628979250036964654626976696216767932883014208581674795403219775123302250741368170264603610097644371961447547458152515423257157569789192972900276931407991386060840458987742735036922534643147489436259464644422533523440201428562136165202443967023616564173052506169552551478291629344868433086356772309297842814513532305154721367736063520444953214374101618865340956267144344263200359765264494987961281847666478160254221640081455371846471235694882357942171355670886522265191208834006506482193278187330367385525001319663826799984381166574777141270495044653534838394634448873401787778420440470610878928149468727345814760870244720825360646542169498930976718454189832395242010798268170579253327482556397799215676400797580529751437854828934226064256522797824956529947520314816480584324993533970008430205629145629316441103498655840146687047490444597082209153103135477963158153464452331485915968027605802718608589863180392274074867884595693596345902841248957656453319595685314841169477793817190764533371789176490679861456962743536397702017135806723225219073138232821797000884910722319043281453082187805891011524542901625677863041018704645336214695744827038184358531413897905625772622537763608)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393961414839523576639461411982689271926713]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 442 s31 19968 (Replay.Compact.unpack 442 19968 1093528655243905166831623994885355136263357435976874806588739754978317481166044588468647924492625879442395350122627726505256500771987335651644402672939843519312236242301419916572900511612724829007053710087280209132767730034746754743442742204023159607340913087933244368000645698126345363705206783462152998476143777740719445516665029440152865316814729556378786782994411831196711227334665885052486583097495283160647011095924567016176485600550919250019039426311914021122760162556198495706988328063124646861555667289947566554380736362861167081119691889822428184998973191373677333163885620795709928363573525994770814817653999834042941649229598933371799360439470854532828475285989713752636545860371596848899301061551096892992139814760095361684540334117104700936154715442766251951827531753795992724470033801416675812701523193578706766520159504345306107782888469764558516767948740424439187030966632726327577950298909267958842397757183373495698279078424172495473080948894701060433898972661195891920864738443775600348047910544044561323603081781996267556635220565480658057181721193827554081597999722456646944894276027497740738514412123792489941469873245947487482505734904932902762430731630029099690615358369254355573785630830997815179582562682259390864273583874885580141845528322544589054087259573558899515070464239909050341288490534465183682888022490468270716815279903487395737958011905050466805477767781899173554251341815830728322499218018898799503456545612716215234783745841838489483923606101791195994688858775727225525843084359416692025053114620183166409747649743991082763928627522977578923802751280336596548595754492813996975963749949192048156836556145651808357921021561566405069307976343157312468845979191432290953679384246493924370609805917694867293888060883297254063856941895907782187744065384012495229468339929800877363383752564505647531633349710451725011212114456886759780313294194984348987492438255476590458011305228558564740475987365135403161384605912515593449943754864211081030526022146950443124451640989502153857397447484422052774709740204849632385793955103232616717893908959458104367763507219814519861486347605313776339003897753765664165845900513336458541802722631088106643794966073001501843502219675845504331461591833844824286007398941984522968271439460286639702841428194387532183798009415525561574286962465397334633880223070063706427956505175785784)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461824998106186521799402817309114833437931070317631327241764864 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20409
  rw [show get s32 20409 = 116244402085899461824998106186521799402817309114833437931070317631327241764864 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = false := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461824998106186521799402817309114833437931070317631327241764864 : Nat).testBit i → i=59 ∨ i=157 ∨ i=158 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461824998106186521799402817309114833437931070317631327241764864 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461824998106186521799402817309114833437931070317631327241764864 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461824998106186521799402817309114833437931070317631327241764864 : Nat).testBit i.val → i.val=59 ∨ i.val=157 ∨ i.val=158 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
