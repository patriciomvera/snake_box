import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112711552835717)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992841) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957683957892) (leaf 1237015))))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 47830433718291)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118207768879251)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507017)) (.fork (leaf 88520954912905) (.fork (leaf 119307817394325) (leaf 119307817394313)))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 50029859676187))) (.fork (.fork (leaf 50029725442067) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 51129237020685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 52229017165847) (leaf 52228882915351)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 105014166282391) (leaf 122606352326807))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 35736342749213) (leaf 53328528793629))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (leaf 54428308889603)) (.fork (leaf 23642117529603) (.fork (leaf 54428443107331) (leaf 87650737709102135901454371)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528357404707))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414891845003001860) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196643) (leaf 127004935774371))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (.fork (leaf 97318121824421) (leaf 128104447402121)))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58826892337187)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))) (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 97318524510351))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131404458762415)))))) (.fork (.fork (.fork (.fork (leaf 131403519221903) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (.fork (leaf 35737416605713) (leaf 62126769446957)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 6863008549520194945170)))))) (.fork (.fork (.fork (.fork (leaf 31339772698647) (leaf 65424767508503)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 66524816023577) (.fork (leaf 136901614182553) (leaf 9150449853405433594008)))) (.fork (.fork (leaf 103916399648923) (leaf 105015911276715)) (.fork (leaf 105015911276699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 9298023808194401697948)) (.fork (leaf 9298023808193998979228) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590))))) (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57730333745223) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62128917192777)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8855446076609906933904) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))) (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843141784) (leaf 1794139)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 120410684874907))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (.fork (leaf 9298167940976408625308) (leaf 1826911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 122610245099679)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332690018385))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 141302345474265)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 1925227)))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016824868412175078228012)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 62129856716849) (leaf 62129722695761)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363537) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 112434676557187076642734132) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993))))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 69827243696235) (leaf 69827243696219)))))) (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719069)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69827243663455) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647))) (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178761)))) (.fork (.fork (leaf 3227913) (leaf 3326217)) (.fork (leaf 3178765) (.fork (leaf 3260685) (leaf 3211535)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3359011)))))) (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3309861)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3309867) (.fork (leaf 3391789) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3506479) (.fork (leaf 3522863) (leaf 3359031)))) (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3539277) (leaf 3178833))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3424599) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3211609) (leaf 3539291)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3408231))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3309933))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))))) (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3424627)) (.fork (leaf 3277173) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138823) (leaf 10201653272)) (.fork (leaf 11275395112) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12214919222) (.fork (leaf 12483354682) (leaf 16912539772)))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 15301959780) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 123154966773776) (.fork (leaf 139647641436176) (leaf 92369177608216)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 98966650126366)) (.fork (leaf 100066161770526) (leaf 139648580960286))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 102265856147496) (.fork (leaf 116559507521576) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 98967589650476))) (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 138550008840236) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 100067638165556) (leaf 102266661453876)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (.fork (leaf 12214460470) (leaf 13893025846))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 131953878499386) (.fork (leaf 138550948364346) (leaf 139650460008506)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 131955623329876) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.upC 26 0 [27, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 3 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 1 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 57 3 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151735020720143,46182978195472,81367350284305,81369497767954,151742536912915,310099059052564,327691245096981,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,59379802542113,332092513292322,340888606314531,393665164447780,464033908625445,340889143185446,393666775060519,464035519238184,85771840229417,94567933251626,217713235562539,94568470122540,217713772433453,367281180872750,376077273894959,393669459939376,499222576205873,376077810765874,499224186818611,57720213557,62015180854,62015639607,57718050872,62013018169,178140481753147,230921334984764,230917037920317,459649822396478,512428528144449,459649820430402,512426378563651,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,178141555494989,204530908565582,239715280654415,178141553659984,204529834561617,239718501879890,459650896138323,486040249208916,521224621297749,459650894303318,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,408630210234900743977504869,32174977212080062009446,208931102888039,195736424386664,208930563919977,477245766996074,490440443531371,543217001664620,477245765029997,490439904563310,208932176760943,204533591281776,208931637792881,490441517404274,486042933760115,486042931925108,490440978436213,481642737930358,34536448719079703908471,244119770468472,230925091967097,244119231500410,512434434576507,525629111111804,512434432610429,525628574109822,508035312357503,543222907768960,525628572143745,543220758188162,244120844341379,239722258862212,244120305373317,525630184984710,521231601340551,521231599505544,525629647851657,525629646016650,552017925083275,31947657356,33021399181,31410196622,31409672335,31408623760,33021464721,31946543250,31945494675,33020809364,33020285077,33019236502,26577834135,26576785560,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,274909317206189,274909316681902,257312835670191,556419732115632,547622564827313,547622564303026,556418657849523,556418657325236,538822176313525,279308438048950,266113761120439,266113760596152,266113759547577,279307900653754,279307900129467,279307899080892,261711418069181,261707123101886,560817778692287,547623101763776,547623101239489,560817241297090,560817240772803,279309511921860,274910928015557,274910927491270,279308974526663,279308974002376,560818852565193,556420268658890,556420268134603,556420267086028,560818315169997,560818314645710,560818313597135,552017925607632,552013630640337,25962752060549764190518612958613715,25962752060549764190503218990452949,3723878398533908715133967536343,33945864616760112255194,2416744296976998188237481873628,220051064661213823012311261,295012731564574974149791967,2525699939344351588941450088673,25962752079892577304352679485509859,30506011840789485172599468301488356,25962752021863695240977312612389093,311907879299243541086212327,23909610725211147210984,2416152810,4026765548,6174249197,10469216494,36780085488,38390698226,40538181876,44833149174,3490025720,4026896634,7248122108,11543089406,37853958400,38390829314,41612054788,45907022086,120959970414855,120959969890568,411265404080393,411265403556106,391706724319651455163306251,31289353326164871090444,33650536567599693697293,33650680682787769553166,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,481643813507351,472846644646168,481642737668377,226526510551322,235322603573531,222127925072156,508035851194653,516831944216862,503637265715487,516832481087776,508035312226593,516831405248802,25962752060549764190503219527389476,2525699939344351588937154498853,2357267556681259372349974155558,2525699946428766109927489311017,37635807919851809476907,2079954478262363281442927644972,2079965361398734984301899256109,310730390442951855835975983,110876397873,1399406601705811616492400286812954677154102,20203726429766389912307142815322428,295012141304800008190693693,114094936382,29856974723800339790458176694391103,461828554846805744978694465,461828554846755158853521731,473913975381508598435877188,2476177510334555939557612818757,494455678061052546466844999,2297839181240535331792960917832,23041778044314926414897535674814794,3723878398829110705291095970123,22068380863841420033864592079065420,2367220645020199975997378335053,295012731600610359648588111,2169130895921137032381904654672,2060145022143449308805405741393,2476152119350389026210031046995,2139382855178826834701491671380,116241895765,696982703006230876627884922821027457634650,116243075419,301056917940763964056211805,2416744296976998214624686018911,2060145021258005580073207730528,291385511383846930658562402,36750364204313750999396,461828554846805749273661798,295010370147117758516138344,278084965896596592349352298,33650536567599694778731,3268312835528038054057002471789,291386101679666085457367407,20203726420095426365493659035701619,102823137653,116242747767,2416750342639168027681126224248,102286266745,113023684986,110874038651,101210362236,308311653576219430940381566,301057360662582140735721856,102284431745,3773395991840173693419877044610,696981374102783336584288512231770890441091,113021522308,2466273990020326973536880857478,110337495431,1862087914042038434918423728521,478750269027835068952154506,3723878398533872666537954611595,102285480333,3819501137640591759,3070237586602510439716137669008,696981373615926277934134157719443315626388,2198811231504886504404969623958,162185370026511246986551563982979010967,113022505368,3783299521305122794240196153753,20203548093857361500525246817014174,2466236504464184582819367489952,470287788290532664729211298,105505984931,36750364151517326021028,470277161668759962972721573,67797605706495997883648211980384342441,301058836672367999631790506,3070244840157428127491185906091,302266581756288517379789228,105505788333,3723877189608053071708579172783,102823268784,461828407236833154376339890,3763492480381354750471275680181,10304702164991478401066422056653238,111948763575,301056475002715806500065721,10304702166201142054406405964435901,3773395998924588214412358717888,37192671763905632932290,111950074307,3793203041324257920268678074821,3783299521305122734857978089926,284130628156466261864092103,4169529558678970041954773569993,114095002058,284125610047548079492993484,3723878399419406515654096589261,2357267556681259363553881133518,1881880445346907620353327534543,101211345360,1733320387077744279796490441170,297430878405763610013012435,1733320387077744297390018793940,696981374102783336584288512231770889916886,302266581756288516842918361,37192960000856571285980,37488324078818037895649,37193104116044647141862,3733781915305984538622387294695,16815420743458435572145318164672261282710884847,25962752060549764298607202233389553,101212262898,3070237586602492414317411734005,29856974740725743986936139547644406,30830530399284500837764638853992951,25151356598886822673028006196384248,2357267558304590876233798455801,308312391481982579375968762,86177976827,301058836456188620449812989,3773395991840173693417729036798,106042855935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 381941378861668474249300208982607503383817891261554415638193222328781491073871356406265689945614195602313583512959540636928631190556198297311260574488112678262750617121448703937817237066026433628758871947919816676359466325933265515406217765044003007455795592927434022967061197428237801575580934765937194187082941268646771404343089369617528759024072149037118962663192301416645038767685356447362055014220536710419395204281312966523516351418924885456272804094930608361224570434836728847972299319529441832176537979055108586188793168918338185772724394822574025719938601635413386516314727556469719349083348985531273758555099056202848041251864929210122723936138958124719742875402788250195459198547400901382008246466616783975359961475372583240900439242464509601568356947354590612615800845210204686981334581012892911809773068306724769986362438044460631064283814616646050222648147927239106552954366271219805462364166238749332910401629895787967522850080379079241737606361670859920060421341435502948330531409089031456897107452830484193304119496126518885903273031975778531562716774105683995933559045622440231993172267677983385891240137165161651078951020177450875476583559257551762012599721197414497587547215610500510518248370044052216424814015879862228951307554616204686927907693922957734026531856631046673191100408444578799696558332925312247435793099105746782722556954714408149116314088547603558880176024892919553278623141270255224443096386205631233168687590610677889513093753486989817249626454478672434528714530141605289960608757936182466662386713549540258911224039453663064850326628348521734277263264269304718910928203094545937009222629514460811459908973444257548682880444979296856371568400238335585298414307470615788968205323428613646005856737621850845028166630225886761190456156419964601065834337695918395736790649831147289767393802527012015331088482378179594201353467631785197903049204410793169036771604931809026895726393497349286691323568148199921367185184944769184456017309454997780495092822868151218860337266788985939941550014796499559458266452862038963654893736959467823709760651247793194720804527606506826370192680455899649007844523752828323557743220864909604531448624007265310345935246204721419086131947759981227627803237667572329740609371895114981731491782300232649447918887309401684930130558633064804289447835797809373754791880035616621945137328129040652176114254482021246624311936827168390041379890562225804896727848239607722724426878315857741114159312115902023353248330087855041478640471434940695030962579770576358854611399341701980941208064912531880301560525987596332547177185918216404070180546747298186340441792271253109619909707882004166410833661355942468197609290601072127945068387569051423779013752108931621752618085573637173585609717669913367369451192785323274442651137391620617500551232411435314377925659385925996126583948235432765816529941064786017478928023015634120981258187415741416198709544064153658190232449698802384663437683149095865192721320280573123130073658121040368844525967334042367519379830200035623417484352925691191145730151657013330201088138061945790713575541761569522671593884324796978852352381172993297206298422379788872294684986616366993150735246616957020011342746726473088526708797214421376699299987705718873858065091210669546603776324596181625104359786052276013975654119026040667436158478682906973057365607882942328621501877157089489031073541908775998059919972030459018618149620876952748143172269572185748522376960756389632780847895870668031904656096326381804209930287612791456794614902348112351036991873377261260971008533984897483902267058379784487984940075785715980771033093935023689642820372991599108867790588488635965094461853000503750930063781240452889968751543664402078878914604411090354851300321615279740107434278305326705830961637138895389495420379867153421294260130549232076691469764698671537516696953071835064460601816802344045734661493931079540313941563092275393622213848863986438536050104276169257003500915133043083078084668217920023381656154541388884903041885617632447118565799067668535923861720506317182396487698899660044167479171187636733054976500508592325008044126094951605839599981942249217739098219707210538595423664257220842328882281988656488693779930335398495836705839680731927218217046920429046213264694229208123597684946471111189653926818186504911498968384115622947851028470368922801973945669695009261479739015489421069015580674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70456386216624323759461067773664432642,23041728506159402222755218484400643,111946928644,115170382341,461828554846790351815905799,30992789678531565930422283925426697,3783298311641415349487571767818,30992789678531565930457468298039820,479948568225676996370371088,101210690067,479958604479581744309408277,70457359891139638563532955323616924185,110873776666,29856974723800339231959038557590046,696982703574227489305465605738508566008353,301058836672297609680687650,3783299521304960605267365433892,114097164837,37635771961429442105896,3723877189608053071699988222509,27585315141253940271372237661835823,3723878398533908688737902826034,29856974740725743914825768682164788,3763492480676610742045980365366,3080101211478870072072065389111,28558900509164714133691705498047035,3783299521305122776637540635198,3783299521305122741453168022079,102283252288,3367345621852282965716307153476,25962752021863695313052498836361797,25962752060549764298615999131324998,16876708018982908520069503486530119,102821302856,696982703330828645146361929322973008728652,2416739461273719756106645017165,301058541308290038167605839,3763492480381408725488492253776,25962752089563983969367094224261715,25962752021863695313034906650448476,22717170333585490824875045145940573,30506011840789780536712618435154526,25962752096817538850997489246409312,111947453025,3179160593728676871368181158499,3763492480381408776077034000996,374776154674522877107835494,67798417171261757632956485501488140906,127895220370994013727906730510039206600894300590701,2476177510334501825987165655662,3723878398533818651929728488049,114094019186,113020539507,110873252468,3179184781248251330974113829495,28558900526089675536221329599468152,109799772793,461828554846790343225610874,3793203032468739777816115024507,30506011840789780320504639868670588,29856974723799011120428926998319746,116241764995,29856974740725743914863152077509252,30506011840787714231125196656087685,3080149569840360739476367479431,25962752021863695313052503131984520,305895129976429694563029643,163514598081719703039442596497687450254,34831632655246777520784,1328621887211119427156409704826793602192020,696981373615926283982748220930853237166742,111949288087,2416744296976998214634350711448,454574557099129818909020827,18824344290380910050531342291866288,297428516934256594264887986,696981374102783355927101626065837685215926,83086648750900355681845256572353123000,374784271350003903954096826,301057360662648111433388734,489630011036498777707057857,84415795448678549124482310457865507523,3723878399124258614864468775622,3783299521305122770042350179015,32470161148251430589129,99063206602,696973397761173752458366480077895551161036,84415795448678549124518348053125010126,454574999821002989960434384,37192743583977506771668,37192743713720954688215,3783299521304906568672933286616,26043881735241000870702729293337311,85080896283817780883480220993607144160,116241961699,295011108088938300936131305,127895220419994674564521869248765150071068923040490,85080409377202842203191129046980006646,20284846164662158320711406885868281,168831428945062808904354609130473394948,23909772878986988360453,32321614270791040504583,85080734133492973311210014730942714632,24339961183164980600127593654915849,5709671412661667999511784820056384247224505098,696970071039894946381681397786508253991691,302259497323733320948093708,696982703574187872805471228394173193687821,25962752079892577412450068075025166,37191554706249824998160,34240472037204135482130,102822351636,3763492480676610709047746138901,301058836672403184003355414,470287197922664710911759128,459410703171527897864082202,25962752021863695313052498836493083,85080896402675740690495679971961869085,680637185043761743939122031412482794525470,33060384698677232177952,30507259758095331026126583596061473,374785156793719442012574499,2466254643221779512487256396580,28558900523671824005096054224491301,2515784337298990773604500247335,2377115705658083171548561806120,2515784337298990663651726857001,2377133843235266637691430245162,301058983453607876630287147,308312538371295651678524204,278084522940494462989243181,2377115705658155273132728521518,2218658173032152656622277759791,2387030109256473998780303807280,2466258271770738336373847757617,2515764992124405432542358541106,165508926833421732786123997645828133683,2278072040624450910164612682548,2387030107042252196196579414839,2466254643222374047011697201977,3763492480381408751883483222843,30108185147923100734269,32173968282603196322622,32174472685761461818175,33945288098829181195072,34535439789602838221633,27451890065298370401090,34535655962384952005443,29517529023204852634436,25385530408289024742213,30107896891158669955910,31584104822205691007815,33945288085635041661768,406215605132538870822867785,360275538129065881879253834,340930363831959589640278859,360275538129070279925764940,442483380261475680100225869,336094069753274360757031758,319167042423477278177629007,319167042423459685991584592,355439244338615427194229585,423142632912737698656752466,423142632894712303955415891,423138205676134613663028052,20203726411630140840278752526734166,285340291935918021595534167,308303831273901293110203224,272040779628476411782599513,253902021312832249476518746,324003336069786156507730779,151133585431458815287268188,19554540751508868847466178162594664,1257898213499540007081870234473,1257898213499503969488221246314,3763491271455481050856539722603,3723878398533872686328894493548,3783298311641415378067088446317,35049271596843900279592537636475758,10385831787687244639828752843969397,493256788495342665231176566,493257378863210619048629111,4278451353337037569476274819960,483583611051007752809288569,4278468278593876283036271448954,4120007120223468589941995541371,3961558050225831309006515868540,4090272371908672979719595070334,4209143638755366494641562391424,115168220033,4248735956100614165207198208899,4129915476241102157048018441093,113023030150,4169524719433412293938318611336,116242486153,105504936842,475112864947218479671546764,475123491568991181428036494,106577564559,106578547600,107651437457,484794307758040261008233363,484794898125908214825685909,489619974782594029768020887,489630601404366731524510617,109799248794,109798790043,109798986652,282920816586820938068792221,282920816586820935921308574,282920816586820932163212191,282920816586820940216275872,282920816586820934310695841,282920816586820934847566754,282920816586820942363759523,282920816586820932700083108,2317687329479273208432643675045,2317687329479237166440948110246,2317699420803901007759417152423,2515777080644479539525304587176,34536232493508411921321,2495970040015913455126381728682,30255578934535570723755,34682797512225863111596,4863988760683451311,4863953572553266098,4863988756925354933,26566446318966466548664,26566158057803989259195,26566446288180140970942,301056326636048318546351040,20284796639806441709950702827738052,170826001184781784651494540172781556679,1198451700629332496592531133387,2505892906980683546669371757516,295011403236843491831714765,19797969280834683930489893802906575,5709578821958819400758734010613032421937910736,276876482852898319552910289,307094610216060972338844629,897986070980790432665326748704344868022670013302510554,166173459780896683451945461498086233051,291385954105665107338073052,278084522940494471847613405,295012731618624756815860702,3723878398533530386369204687839,3179184781247963065413590029281,3070237586602510439716138193890,249922448552422044946299815446302200803,26861197825993812513765,35569448322215824233447,11374741344232656209194801026619450052029584361,285340734711818994744169450,285340291701704452694217707,2060145022143449308805405610988,30506962616218127946426125511300078,307100217017576215792096239,2476148492572930182314990343152,2436534410725430145565474788337,2525695107773648276458404778994,2416739461273719756116578145267,37487134910811498943476,2476144861072528324441068770294,34240472021809630516216,37488252071820866032634,2317670402009005334650303419387,26043881732822558899625518589285372,212695952162173332051800077193016939517,20447046011897116604632826269275135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 96965133829655888948682507228339211986770497378182469231908280726292344250129032236287915144662904946019550676348667519761326407859475045734187199224445617700193316783551031742189403637357006174911561351247334389991530775200653343880909221455423147934545011788542530272784739498042178293730451500031050114191863447614018935330722077745419243502696028746487407556956088266795763226768213558672321604584941949104663382788159357652942012221854142894544196317678579302207472756753210907709643302854173638786181312248449859769992833069869979657603181560120665574790671408342820839498175189164302115183141964201447025341945623183815849992010734023586781061125128010670803539982976838382406842803349729124454974424630502973976753138072057760971116743034757996175046793745806013403436149292656915829573402157796673474901577037925290593825017551765669152664312949290374353244645771843051404538207844702528997945175106982816225161184327664233336424588454208847465156471826979368252966660274513641125433667952461805197493335335930027892933080188893042451325230464067812837884785509953939483941442114632293076653800989029489627532499343914593849149817422475191494244674873708197835067522682622080922090939404678533746582796704334823772799936447746583964912126718400097928903494882765617081210814022550019758722855797913957518264060937868336297482933162749972007917986969683733260559496975471511799310473041285188100492264492284517933300656662968591175620651274598046950139963180361810935617119076214668891875979174549763716173552595688134040700950892152538401985239345131528042833351428004248306270654186349406089066186082336405392686465553752207653391947735157197626258958474177607429295548564159409606259166082034958184662506834526097669055124022359562484312254452510566935680021069260968174138288949787616855508645700413323898344360702160105728296567732308144795675632356836573200611761065648811874701270725062338865071357053467285772023988788207001526254662557136307576281773031726401703562780910740444362509304388013715986587683781810139462819599558442411520479368194914584844684492788766743892370757359327200841129650874795036228823623813562414967996069047758085593490605844844214229827014856048654834682901809178526596997615967646555436585475993026340941458364319763178370765296011818470652783439577914073448067660784631559047993952477816299455567282153826429388433251846761097227711723897457866117948316441034619089622640612888856198113914261444388339790358371953232970543910195673443070731834681389827363219357154144737441330275237425132948871419883476883141176185956462443125872920424920514662660739101837434690594866838578072983617623283025410682443136945512182696210861560264369568955058082808827524444963783760300331994870300323570422004597296030911176769624756193768441264159105210307812534229118854586374125587615172069580273775078701101710680649665546740177785364916669984796316633411470232503552335748023886688881867618118234799518715156511814652870491955377739181996927293512149530416085180445851175640737989005925243163929867408944204691542295986360779368274943151545560109013908475007261285309868551040802176164689407181607509263370740951483062692777783315931852741220193912533607155495721153248631619171855235682299646777944331399167473402015563989988447629459817977078096895149065070450483372733052761889804801890400759563090708686129496638711325471220382068856432086631738534135769696433818584490479428117010481704010047953076921338552058166558087698753513673986236375403594259103927863017208653686588041692613577447522537549273178985962442947620424601011347782085387703717679996131050567507467968484990265172267612541067013420859991205656470080884152142037204364968657123395503757069238000169495790710054799123100744400014192532372934419238913309851973675475258484693412663345409809388530545533322287533924474004014754315713201261512931694208730660018596445781716617905172903152790554722101591769099122148069824205383771156252861472720715913317495358618962887885)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [17201147286443001141712603029738498,459424427603199320989242371,388083340809480362934342661,17363723542420277028722620306691078,2228560484715800079741590737927,85080734133505068915752721102109676555,2387034944959824514894530221069,37192960029468036305935,249913038346299138246847887147439756306,167502525477800362327216208234809529365,155537688445777277236280410644284052503,2347406355559875410397355840538,99064255515,2416735833167915194939288753180,2416739461273719753907621893151,696978715322273227600782983254887592301601,27156778182317086839843,268409573888093161519682597,2545499734240176183113789084711,156867889997223168094216690581917799465,2525624985795799388758018593837,162184639830051325739460439622682809390,2129510768264001333967905723439,308313128739163604153668657,1388516236492808304884639103105871231194164,308312391481982578569745461,308312981921943310526551094,20284846164660682419062520606200887,3723878398533314149815147074616,264782796933714012697236539,166172485977601756558102564550025909310,308303831273901288814613567,34978161647371867460672,2416739461273719729718365951041,1388516236492808264988463652206658511836228,2238410805652363463629657445445,411048357058066173695497293,2198811229143595156785464644687,166173297343346817027320409715485774928,2099788120866915185882015339601,696981374102783355927101626065837685740626,308312391481967185406956627,166172485670591416561234960056685761622,10385851615277841612275916682859607,2545509405499051036976123712601,304675870953345364148524122,3367337156862788462685952021595,3763492480676610673863373526108,2387020430027524740010880537694,3842681951956134581177951196255,27599572119661793907813,3921925832277013384419533460583,32173968282603196486760,32616654085183168975977,1377619889186025468461773542318469958734956,287759176754980183470412913,696981374021624002115848816784934402692211,2307797108824709400086336640117,4107742508908418166,213351479155282403243602101392794981496,2218658173031540118692564702331,45677323562231731524274072920384882694458347558012,696982703249649489134464017534816590238845,696982703249649489134168797521465664574591,37045314008291889779841,2357267558304572857436169507971,5397357526731373475494443725714463767805498501,18661936406338383646187279353517190,297430878405763593101481095,295012731672674566862410888,2436538037945628872629344212105,295010370201160965587342474,1328615238961551985239647757752367322895499,1285058431381376831205612551995172253734034,297428516934256610371114131,15173025213057470253266557074019500,36455018197933184128174,285340734711792596531975343,34831632655242214118577,2159214076980476694651882575029,35126023839124121130169,32764840562511371801790,297428959638095568348845249,696982703574217583366856150860193460917442,2357267556533577324573147829443,25962752021863400093072131648689348,20447154954256206821151155791467719,1372184672503469469728330842999766121256142,11240887867063642683024572968519548056114762960,1372184672503469469728330842999769879418065,628608254103506612568437919512816461300472569293975172124856489174,276876482834883922386097369,25151356650877569018342764038395098,3783299521305176813237878625499,28042438110221288936669,3549179592655148255,27156489905753658496226,20284618318405260805208295334188259,1361287663909043520254777381361671472125156,2357263929903800535059519706342,227305653569584767202825448,1328622551013761494998710587227714130416873,25962752021863400093072132722431210,272040040677724198036313323,290167582453918325531743468,168822178809387606603971444087015478510,17363723542421162508475751477155055,25962752079892577412441265270199537,14929656121781454110424799922885876,31879811277092125316342,4209150892753006033583738459383,1285060426603059688532028858361087620945144,295009779833293012843762937,33208084954392925541627,11151407181958173927533208355902877496682091772,3763492480381156550297638573309,67797605706495997293460516603259196671,37192905966481298560257,3783299521305176784648696468738,2812787161613437932002821412099,166172729079313701009882182610144007428,2416720116099134423836301366533,2268172147088005049414071227657,2297859734160186512993977931018,2436561009897618968197820126476,461828554846816746537981198,2357324384901914691888170341648,278084522580105321355285777,304684728399169200084915476,2693894148418124077380078540055,2287990063768852693607158781209,301058541308287839143499035,1361292982525234388692270779564035243087134,25962752021863400093087530717975839,305895130084535885419648289,26566230119793120908578,305895277640419090263315747,3892234614885201898028365321509,461828407020607583086941478,273244834714925284021343527,2080011867345974132072969990744461946950954,85080734004727866412416634278225384748,3763488853161210035830299432238,295012731618629172311758127,3070244848864273304883368334640,2278081712621303637556715984177,2466267943767591063765951059251,17525824341162468728607610947966262,261155133526676654541411640,20203587747833760903694381546607929,2515784337298990663649847809338,74445774203715787254945616538280203579,23909772878988867474748,34241282748907394602302,374785156793719442013099328,67798741600669224645452894423341995330,3763492480676610709049088316739,3763492480381408725489834431812,303470489178688600149726534,1383073708244919693518825412260563230987593,3723877189608053051911195858251,24339485792427016597706669793252685,20284568800803837126079475362960720,2822654423304230979103673423185,30506011840789780536712614946051410,30506011840789780536712617361970515,33059303711606328694101,25962752096817538851015077942564183,301058836456188616423282008,3763491271455481086042254513499,2466267935355065087440246281565,229723357652873638582654308,2515764992124333300174819038565,25962752060549764298615998326019431,3070233959825051595825124316520,395860426495339,305895129976429699126924652,1782829525430318214067821090158,3763492480381156539303864472943,2060145022143431281212756727152,10304682343441378528099473394308469,2545504569648414833844825363831,2387032521352242679496432883065,2416735833167915194939288622458,20528215254729396253992505972135291,305895130138592277502956924,1355848464654430051047490965408737945851262,1355848464654430051046900471439995635897727,1339504275433248199851735018755239886591360,745385576194913172782740968224237953044750020216755590,1339509593156626763700139559857064060261767,262368634679266714182948232,2476167837747515523384649160073,19554233678300153756698561294374282,301058097577487400984384908,297428369414349415783273870,23041778062448813709110373809427855,549962108707949380422198944963818795701654,28558890586300848794977315641628055,2297892374567020304221400700314,24339961183164980600127596876305819,1361275700532760972760074446187065226433951,2476149696628070683185024570785,305892768721132862574302627,302264220284781517201020324,18662085000253069805359697367799205,244588336937372382973137612716209870246,238184952586128548187149735,2228552017806835285576793920937,25962742176372263129407868882032043,388084079850313365321618861,302259497323715728765457838,2476144861367676229619079419311,272040631477986096472167859,37487819466748268156341,212694653870081251430629978591428777398,37488107906035924112825,29856974740725743968868964479964603,2466258269556516533790123365821,20203389670173920325162622638495169,165508034338011656914704167574158579141,302267762492004611255801286,2387033729982914386746694342090,35049241881443712377145271124760011,615300976753017211059428764651775691265485,2079970197102013431823213237711,217632180797026935816590801,256318840042486368486102482,13827159004460654736820486876101890863656539604,16950254236503935526301952709224730419492754901,20203617480155368577825328063583704,213351479155266679680882796648219743710,25962752094399687139728229582411231,3070166259093691409269766526432,1252388663023489107927883102951678899000802,295010370201167567222085091,17688044003908358672250771307369957,74445774203715786664649797383481398759,284125314881608709078586856,291385954159734693022897641,3723878398533872664338930374123,3367337155682124784364033807853,3070196483124643542324197758447,1328619227943772032709028327721058545833456,34978125583382422361585,4129908220029492986305797821938,1355848464654271575379649322934668434740723,1328614575402279006252855588328451545372148,307104349142302925967627765,33507511276721658901699567054591478,4129922732009719192465010726391,3169263123504034417097611056633,33060384707474399073787,30831481242412103922122629107848700,1355847134777367443422545699052130894747133,1388518230496991906639430156033233550906879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1964837053035321383238913511097509484219920408672177789726188681615054722370787421938515907881731027825676120033907824331466157883808109238138613742909264054779215207455426786466309175745916403977796985166043806634436197066144698810357264931600901934748494936473940257898221210032823503428328440926904783479648058097177865770493563696427020200271745673148888145369947685942445501944233207271747829413013847415741154954611247094612573050811568214898511889042141882849889527831933150020614238559354305673458451270655303883132453726564194514463688225928857287946473220392986069883436813555561332691110980297142570507232108452019223622950087353903792035364669915147497941032782586101543178711714114302080860344230709862812299938868388905965464995771149569258491688350286527236975288918890775386862650077869982462828117398726670731113408087942201261535815686438193832959672880394269909906730214807791057139822606103848712836724373112801549833334791422574778047234634758497819375867851043168176682173862291883047591536423951766021000470893260928159232370308710060164370873158432321063215773186234578935999238190587295649671613176573393495539270983403045780493914708486446278325333885690914719702794068230903926080975378485765832802317055677883137786460366102826664498475440188195552708453069141914085661704613614842567626701413618670802714468022491885406005145312116516555015218380314339484877367443518367761470162896272243625340148820562249498696811850831117593571630366185909246803814278045872141689015721514923392778536005239878337192098303454390816869859131525301029623661865861370895139581707684350732694808268166623749110016960505030351290410840358131626135518373894767946596787573341550442531464581374631287390989900622849572003699422880329753755518475334464837829524741902852418544449443744317070734570450641061670111195680653900681334860240580165796033632653551282352217237782221614842831622537877470109995061192778659000879232422288264910279561977234928767293792351212863365731357404599116100609531581158570341637532853417562862781050279598612155960790319271658284631720360448005676774813681384711875203158533427484623397410026593570767389359894061240584337993188659680252532318335151314363249451693981943673225884233456359374173417986321425572001424343762880152825179743061743906328143043290166938644240512894457787651222449948446126422114562875190706908710676888365585621677906265141849102461695164032460899270539146372481298430535824853162561002762487025204313761612227071619038634309393080795938664208084473007078165364252341095247061165963478531769788096077835145026357826492824516718218359611344271547859648965474752319563786420497143267120485682543417570578886047269485764226687283904531739432179363003318136647446875089204542327086170793830715738507682631901801935940869828439627757038208626848957636296874127806783071571593414254892402000696318136101491360600003681047078248888007729414238477123813643594972392489116463002174616953764576461952220201662464696170681642694756509569792948353693687854394067936475121336107986126485627924720029145342013379317585595286317413276349314320562200415074154618265211942589252899020956891242494792908814622839820609094639546215820738869031886580387449333209001055210947361153625254976466485326859681956591252345251762540084377926910164642750653230233544041762263217422562979702219059128589582456307167176633357170613826745264314992616560037223590545900183088682066535282770109709058681936590938851666232740014844222657531113162586389281110507225273594655425636249460787792169775447284405220604018100880479405257073700836037552091404977370763117535075827493603486713444052025163798992025400360410232661792074093678524252685398207094029972441338500385819607315945020804962564644375826585367532121353499416902933394862396828154979786357131958647492283161216045724843779312145410572925084131966848114)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37340732067863076673024,2337443590648406740183667611137,2268149173217337386396398392839,308312391481989175639512586,34481304688683962324103680413308429,475123491568997776618755599,10142324010852117916111627854059030,22717170333585490806856248589948443,11151407181958173927523536506173738311996511772,3723878398533818590357076350507,25962752021863400093072132722693676,11240925980015937127349155277335908410836555320,36602663981589582616122,25962752021863400093087526422353468,1633553424954927371564205739463043518436927,32616690140372225660486,37192960029470452225608,30698553024673011177034,2297888753102746234897924625995,290177470125147744106059340,304682366351142062699189838,37488323869908681135695,37488324131594596030034,680645826161727554313344410589044968658516,307093723817705459116807765,37635645810052944598614,35421856282648058959447,37340443892473248224856,35126834603619243169371,2387032527107626839289903060574,36750039923142027220578,1782829524102062568768185964131,19960278086147424687357187027768932,308303831273890294772242021,454574999820961199659193958,291385954105702490733385322,272040041236183747312162411,459410555597559907776632428,308311652477198167364376175,291384329711228145885451890,264782796915679820830971507,454574999820965605759784564,2268178192159897108293098444405,2337507670653596717376547755638,169496610751428861382365099865065264759,2486073775323033812326495164024,156867484299484476465528875971943995001,2971186667866548685143282325114,3723869935610413561351290263163,3783298311641415384663353431676,3723878398533908750318340183678,10304553583165017636569135665092223,10142403270453049909069244167624320,20284578701906152033814639065142913,1312287004208619690570959104773857100633730,20608176124192823071773857920718467,9087618921352024811390322480584324,1388518230010332960713868449298054175659653,84415876746671973370733302711711667846,85080896432395979681468193672747456135,85080409565416877166995646704291878536,166172810535768285987940306368754325129,253907698650631607918955630976775788171,146232849007118906576016459992380610188,85080733846238899944036504130804291221,169496854308714830139764693340192052886,2052663664323876836022251746954880496637591,90989450175546810246625740671404908026096034387608,15612209517943605191394862202922440310777484953,15612209523925131172426983630989572082039035546,109617440305272269612466644128948348147298585482907,128617809089700860333219428829049656055407378110112,307103759765233473282512545,305890702577699229794440866,305892915610443749014705827,1383028513519319031011381669332393653081812,3179183572322485750752964515541,691534197289090749127813928426111381804759,124297422654317610506259182492243859161,37045548195469024040667,20203577843105996864890802501654238,211586961295173613380835039,276871612173775768615229153,220051064769300215679817443,2416744297419774144188359546596,152215024054979786133231302857736197863,2505877188731221021286993630953,10884048715314325628370259342148831695450281706,2436534410725430145565474985709,2139417916241367092773257385711,165508683404873060615665864757854476016,2387032521352242677289356564209,1383067065512405380930203855465059253360371,2416735833167915199338140571380,276876482852902735050086133,2505892904176598281485359748855,90988870247249385587947681484948158317568133306105,15173025228775276867791585988450044,2357267558304572857429726271229,206045106446334796104778444346120410878,18661936406338383502072091277661954,691534862065506381993547226121776928298757,279289906552890390252820246,1743228743095197694121862141732,38169339796712547839398329046806206411855770459511655730124592,37488324114002409985845,9902565446186700534591874487618381751128823615,69429669232051677124416843215869969044058628822851,284121477454383237738665797,461847149182795861154797383,147557452118304319804140125548139714398,1355827192138204139176572763836292007597919,2268180609716298314190660704096,696982698705854903083654755735878830331745,3070244840157428127491186431842,37340497948865331533667,272038565226472660842092388,10304702164991035156725125017769829,149552754594025960508502722176594220903,2515784337299044816800028694376,305894244640800547561445226,14929596692195906993150097472231276,308312981921837736203884397,1822460533715320677875035838318,156867889997223168094216697181403486064,3070233967941727076852239112049,1328615239042711351140158763148775758894964,1257898208186355214924024420213,14929656121781454110374215408588663,2525695107773648283055474546552,2525695110135119790055116445561,308311653576219420471170939,3783299521305050719057461843837,960849276335010646989219394831348487276977704111642499,2287939287703819239665168750469,37340209683300512241543,299840169314225702336862089,249914336579003946905232768219685197707,2377115707429132776201392887692,1306833179064160693308016429454718853060495,93911472070385992778062734750339470909445559162770,3763488851832612035582506211220,3763492480381246611295070230421,217632032502421442363266966,14604850333388930756313263725516696,2387025266911683102404143880089,302263925118853128749946778,3733781917667456036819493722011,165508034357877941549547489902951274396,25962752096817538851017276697384861,2505877187107222980264029984672,33650104048291151484833,31288920806856328877986,37488252021223999969191,249914985735011543939480790806956742569,35421784130494945859499,10705577402895227031961643980859141443647313836,5709649626614249296138148410325377285687842734,168827534217347835416743207786672625583,46773717399171625735843722117222749611707318441907,1355837825962170399158381372958099461773236,270825949751560991858005942,24502408684908899884795727566804919,2003751407858846420722367051300829188855738,307094019776269566512961468,308310915688318925056415678,2307781386147956292213910673344,291385954105731089848113091,23041411559657060924858603296430020,10526975422710952456220912895759447642076747719,85080734143406172115689785660422920138,85080896432393562271902303833058973645,11107110607826284781972492337255919161458694096,423142632894712304760723409,11106936357996168308141738079490894631991384021,3793203037191682791815397775318,66506353463810257376766649491150455893091083622360,305885831898583260891944921,213351478877943934578174558548930467808,74445774203719413442108641271005517793,85080409535702689889409533987412514786,1399406596593901547714207116681291455797220,3783433712218764051448315221989,2377124170352591945170738092006,305893801648711407458752489,10304702164991035156725125017737194,3763488853161210035821708482539,4278471909355921905637561997293,147559723946268470440102358536611829742,8276074915343749957855447611545584,7061745375082158065,11107110618461406980922778055868146856412977140,1377623208685944369152474786069924340701179,305892768649057676350330877,85080896313528341826221234811581732863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9964563388941591745433552634195250723737421334863104138153651004494289879514421696204697730045294108036738968923919510622705932432100880009796402712387887738457899402031050960002876624932645820228137145801246871629028885213466463272238539054817919936238920145400779815089106648502599308385161206496574083064519357687621422714166375152259992027604872687533890667725845593841589271104650460776003970235043194719488901183802338251121559365504144913024963900392496335192953462375850273418885725130451639545146918421254291438212477432669043660634329228621055112231596234036725838476702021659682972665377030978998003643372231481037835636371481001643584733732098980750101374433970486835397528910013446456830596001546986669456945508820729789431467129616272888568874645684129577217633229719663426452928447130082080535483199277987505394228402206403657122494553902465811839023215137933865125664744126662507883775170748408942360290511938577341363161763862245728402178305536307466040644880892344370123923074400312173860750084302369539872623438476835100191054393356628551163563680640536668526354984381103418996016113713682454815149485311185222306425250934008755193842491950632682800372941386850299888452208887157424820442437248119806815330531998394094549915242653051075712228754013981891116427571117929079211052637952609849509093659562143629916551801653138254563034070329955874397498232421761018341814356741240064278664509131990310797580556665395166698545937679453097279812577644955936467508017949096740687448858045591126545401077526450665216248567151214078277258019287085791834075053723017524617196105431390956800416010736002475944809460509996986456236914678292964745812837563951481125858191807448817408169135069821602676808198071737995431624962416266150644381365907582323090680616431027219873226118678318329948731567151745499401622600701600070014240381191551209337595112681544124070521997744262401460979157758056096272736942437022482502296381652733208802600395279622978881841081197784459552017715788441020765618146259094889196978999732558356674286114556484324783774722729240793843387144171731252570323640624284826505014884190504017447070294137021638988980146094577333869724056108809775953651380124717728140766915800948812898585017087839138725334123663981791620270836611857529794860810812186581908877085680067221372458438852143662125708553883157763825128881201521353953649928083589806194819189993743157299338500545548361378440655311447317537472660695985115146554657343085137947535934792074422703359287425106882801182263606838613906898016464964194439538442265948521679995051052971593030780767653270515625191462483525480885506313371740073519561794048057038160463712635303824672186433285142375337266049169420670033179092067894349436574093589186028357594270619121018735250444071495118740292141514372725291387315389766946258867249244850261657395452789554960461366272539024283373115607031807643414381135019835076652603633009061519093061805586401778102678685827257636776142181544615313015145958633255155239227308457006439384410727750239866913944292895981940715571452119810888136232964980124267292951307105305847955822575883929364025654429054866492198059549439109110535594286380615944643989647114521839941950324868473798831193689733625366305948335253982074292006275672304945096757589162263021942480691663831229613629020819038109806386465585277666878042242932666668588606583886488769384012310445157485104493105188295799558343967678457688757124499646407800600162487013962075804025203049920654134276221706059738626925138385762487280938391659327990972529424436379747230785143916617988130637995861983200568051594726844313012341706469318374458698084721018674450851801308224844620764403174438440709411982)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10304583293725960377582953639680000,3486193907448908450652113344514,23285474029140240649479316111661062,257879967858113016070566487371965274122,4090275999424091667344141686797,291385953727318742602651663,1377607923699807780424429990072978085910546,217627899927345770741667859,3723878398533872686337485445141,8631829093841191302476689260191927645102911893593710270490,3644650234838854561046080100380,1328619227943643245838070093899788701014047,4558194811560859681,3525789855851890215112350799908,3783299521305122741461758973991,17039772999334722879350224727990971728993458216,295010370147117773816502315,11107110613143602472762827448205795659154593839,166171431005100277556888149540350040112,84415795567535306647334745246839347251,28042221911050895464502,10705642750403578650400452228272532886887471159,84415146411566400552751388912343619644,30107896902154591836221,980081014338009270775059137010055346526270,3892301097835224281330818881599,3852687016578092112534046906432,4011143341606620787721134807105,4040853910519472292437958465602,3922011666748075786047642540099,3971529268319490997043607509060,3852687024548094490653291583558,3892301105805226659450063558727,4050757422863752956517906782280,3931915179092356450127590856777,32129119577628637827801841764046922,65773149525052036559830401709649775054762383972428,31885730681728368820354685453899853,980083673118519399100934949865848626616398,119639607239563780586154025749323389007,119640824302985869939870734900773918800,3892301105805226666045254277201,1053656457583983062156214042146859813224137335150680146,980083674092193914413082402358827340208211,75530502050499799250445957295689750719478672516471204815771735,8028948908656068092696797700184838027505506392,7871435912258731417001575709177045499938101148896893016153,47376013505533782851294317408803896940964821287603193764283617935743981662,28558900526089675608294316799989856,168165272978969400483782692774018193508,843985350860082419092234848855494279075941,8028959799020063963227816162058742427321309287,20528215261982803525615111791057000,56377825827973983311977,3723877189607782855722345994346,3367337155829698736953710188655,1377619889185985844709109853232639789111409,308312981921908126154987634,2337458099824367543779434043540,1388477019642057945423347517201267591616682,1916702915783829464412121803398435084114114,11151646763342011322806147712623833068886169807,217629080518937895750244617,769334107801040065052877899092115151073153025148098827,25962752096824622490822376517245198,11151657661685350857058339083876003121695693072,1377619889023805804504891491481029480552722,305893064049206229434767635,86236982700962406315917021989124600292341467191575,84415795567515961177601501204367513880,620391377355021546716165512388001540544447369586603371082790934836,1263281024756160344089228515360988009732405,32765309057824266590519,217632326569434120622479674,422945496434573342670480913104944138489225507382201322463076194760,3464769506792024823156579640155702385343946208068477364039824245168638,11285489356129528426014023710413951505681488383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 127938854726244327617224125964934423546593682941356721074643594431697101782368517093443899786856619370162105153254051904500019090392524042214055259402669635434568258132320501992703758402662000981986645304136674725806021703536124405260413735426866607279322210395099469310659024469089713687343752102464850659267354158464433890712037118713444369611221964718725367910850587886844205819716365903929029475421065670428226812921149013739992922238380386915975449681873039973560381793534903173942279027859903791613345273557423741241977338808996249973875248938254592910934169740309861382317481886393592734913763047985099891322252257977536766100883927878520550820819279197446501780254323674534129347086029969593045680297602361072535737510555196525775498704614121146884208571891728883247024186552738746956460451009800392456446754670393196295575483042715346098712625068560658287563103103461288773808880627538392023118341783042285709838404287192868398195660244853426868136300898479027593261654753690420922456724618864143400500238003139616870752037177006336122397019482179692548406856918452238851062912901644421792961708459588101566521442023523227271169698068351484302424463704106305260159057803227971873307676202169544454355983802397651371387084239254656330609895757035180473414354016438083637956499940303631775187509610467536881269674436817503144492269754962422792719502110935130078594081465464663019252174446276732984849616317952173250267632006336839359520689134860155099203159907990876415727017159488076327172594954298091765455991043255535408171305530801463492413121485545787775794081826064130147007564607054944836666576099173587052179356351873849087518899759162038253702899336966151449149103206899450236245935521074011271038310986521214960900391170120914370542796829983245109353595724473328615874156830098155555897222166089090823177015046970548102152877349260983155722954546571070524349024844194679595562838966452403310545677383119038912084062206187335740560085344375467028516072177295366074042071354358035922792797254666081321496692864052777356836989842594243091798366613775716306932999728317332944407889617906415586668572372895744308819179451623201820442952494468860749478384276896782896435795542697990322956459091171790065378822103301939328760219846116399097735188861042331412570362809453246295458751972130890847189128127383376429141817466296871205633018511127601914300947471276071790600646544265578662730586922325991766893743794346333969822252596527481364133580822566886751587181466601107876746447239909469986708805622221209391251036787979532764154644017562660102939485269929517641027664182241295983574630823198149857261788740797515406185076040618459502882061145341932164825810217831419796884243801202979708387178599113649231934676809408884303833775519592298327580652608105986538641826464855472906202146735353207996355142166672625373249187972358341981702291406186041578456586424799740211646479818825450840530971928512355614377076316837213236447125713970318021024315378994592450407402481972456623378525809168769123846820452110241992120448256138913124004204318689673588071080605172974715287445777227918872204)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2684071627462695511148518316632,51629088920224311552417912339394779963316661068898033061501638,11151407182623355852711282197743343630145952457,229719372543494804548065996,33059159596418252839630,1257883702847407272653900192464,1399406600569778733532290865372665933863647,1355847134452363548352125479231965225425633,8386098439134141919428734900832957557265537804,8028959806996405533222039638571026842432772881,1355839819479536582941381068806713564076821,1822460534305670535827316448246,422945496532688975150136844309996122331999548460931962236637715449,51629088956158252487911452414534245826066007990585779003759610,642511599809138600658772494793726065515515,4960926403289986977155376526750773376955850938370793877127422049197055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15329504050502085049545129634228914743813307432745209808257698969352594551720027211243504819127378679293017984800166032824711525783189814147974198570380664086555670329444300205471698998067634968447042586977447166236404533281358256440381585602303781507655176285245897073292353731469618674956972856153092127282655413380225465277056799992957917049362039160507943245002349409136574753749477345158788304047364109891316937202038493421743712538844428048553205886263363512495495312636886051738754833365093700021965760399982202327970276826998964939596534723118528687908912850407847977852117116908464133374744372035973357555978807892888129922028045154430856408529461028238647957564220173649289403700527371752557198544368182373396910346724301434166170415293513965844668203259527897592077004772768274766462186990699610862837730969504633597416173065328240223764593021457994896700505667934589212119489465698123719206054683126897716045925185061547155298228471079741195174526917186418142856890596246169069558037700282124775977694845203750370264989110241745790847362533285489484852411825688403200802530956407313943776897518140885766162640341333337226724258414847624978467894820738932522896127285115117412581135435624722569437612588174799001092869253847558420304604753032613136718044549314012666402789319567139294832073618305949750182328082136480547320197984884849407849984906166472648502132090119403629924638046318969356038024322935486127631197818503533163809251029334990808229479925953065309809911725293949934843955722119731596608290873765453012849149829335763168724908287261826955977217517410673272760967897329467027594375033094226233181459565170822625530231368981171044549799970210514285957078416367517025867944490645224952908320608230178885544284178343459877520908109873424644571444142080054165594528495039116862105084836470236882146313602064260080763832230495263090559330438093164140953651698357143990197529992387879361614968425778969281455761788366581929405022354047309516397315174813245774057541184067870105816873230994479628314133530218378187031435145591898887609927950228169491592127514589419350046260517431289564387611451525955594754316188303520335936776712307681365891530640976245021778577985215831073191019237286501468311563513882271973018549943127711469954165921296606850294399571608023437865435247891913324826419958035836434413227772360578601512007683679599494296511463523786245720986108647364199467794558605695002958184718337169099499062941495127262684833141786305631251490404919780619401060675147826507940517406801587657986373476469040526331935466415900830243667056697512808984515091227115806886400583769057895935674418085079612161868251495186488872102693946298111663338213678482256897605400514776670667291800661402068524324723467541432994605277549530332437363558789861619507738259265842742391110618146724018973853517652846848955345012745)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [411052931922660649335397447,2416724952245188803124070227018,20690375489098812167632821675498571,1822439979614915722181572041816,4040782583748739252703300099162,26043881727983313431868122499685470,217632180869227491599457376,411066804432659228805176418,25962128096456822802567497016450148,84415876746691316183847136778507492455,22067737062483081221959263700819049,149552754593912308642416958951109074030,483588923893469157392063599,769333376291756500077218953782435384948410091985345649,302264220284781517737892978,20203617433007261540937946585767027,705957613967862468991450451074962768513714237874823216676240301175,3070215825937757376390993779833,23193337354678482212879575172190827084369091283724559902443817919616702187351669152897,29856974723800339790458168908749954,31879288760580645821572,1225136165634260676948135037373064032033925,296219591114641966700993673,62273263119500922005046998198009659036800887300409280518364299,156867484299484477055626486165603490958,11463971551604790058553810532699351082895121553,25962752079892577376412467714366610,11374665093064539861115075850241315261124320412,11151407181958173848295373992143592318597471408,31436620943808122166450,302264663042668083249224883,8028948916632328681618710944196503638963854516,65773149525052036559820483681635216654285534338229,980129537083051876512369865603786002570422,65773149443376956446595659511041750156704953343160,1328619227943653189253969730189225512017196,1170690981328400896577771025129910946700589,1208826539343171935518875293334841816456495,1176138163659433873485695851937959815814448,696981374102753636903678039636835883294005,301057360662522765765614903,28558900509164714169720502517013817,2297839180797813474023931682106,16414736981689524947233096101202041478446587202,9024387426292149115675112204876121785485342576423749033284,169496042893479979591863518104626273606,90989450219105611668418170605099632236240385482056,538820583354279380921662961180010948271576404565957964,1355804594369740819814016977929560787656013,374784271350003903954623826,2317700629729882789380047379878,696981374102753636903678039636835883818466,308312833789489383155113443,3179184781838457049551477841380,212792345033652725940264421,579274657343784501690655370805927760746330578144090486994442526186,460776632242726119232105714733325327461847448583449356086278921712,229721881895335532666101235,20689840638550384544065967921700349,51629137972070317370292738032769490341141299195613068328345087]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3403260414182258479701620979727213228483679910926337344763228772492974624137379361600803025587133701800471115566252750079238755614001471070426653728964242816517613138762513491234083376317574653819225304106551318699127506326834425470296354713491385264474714194687719890065183088550205520067087063810512700564878537328232227273747346178200063592069508241811329431084310893784699857530632867203789848123845504891258685690592598331881303537020846190916691045631178066968738097619549857655751050730932544013383760950693742262743023742993538013040087890683906073658964534698851450547021499319773034013630744157263180738564892994809396881570306533141809367828913660413705861653468428058484970267078133960364468980637494771637200319096514895498451229816676366046517785196834075791490466306721785864191924242859291295132608357949651680359357265386776987121400386026331379963377293016832062602245868767744512465521516795750417012704427633800936008034032449534524216378941631132327988738147381020419907324850975658400598344260547369192707286488347073116041688372352751113412912687054673961992585759572314801972108177294538642416995900465045292815692630193404101127111987487675881498095784794166696429494269753361246263336373585326747064849253258357305447553313915620427407240102919695761614092849676250024656148433378351848069209200270878357039183440410398138617872125304129699407322997016422138166316116438384734381226886050049642465375576313910933560255312924414005498274024851993267896321946794731616224105507441493320727654493215694037483688462749950735579797343183547248616602823948167946970733124337999174993768038674431163945526780538866431507973303341329734890980833736432775149521437547394793160378490712550937655564162486033335124121621161518820233271216638670868700247636790213181560246985895035098255327099251902688178773810148078439867012263245591314668203938950878515025481818132952023421707832373197566795958611508204274704918738990423852554983092807803805354119963165281254233102702298549003931175018451037427808796668474062780309293417341982629587738282719418928828626769646125217273778028239651956235400401129845683325452577679478003849369206191869984322894263453727220364887518870950304376651728191894118968361774213247207632715291128401255956753431625695959571361244535847887732467409022434239625606898104821355487616827253677102017684085027534997647851932940754257511795263941619243795148113134696939948080569938748017084473650848543075293220659445383792080155316306844943020002213750080213649741242696378175425756055918038905673559960525345213803459912625526930222129792353068976878014934492888231636013782884551842646395919571288759580415072956349176320582101359537844358257442591096213285667002900576937504808315298298468096434535430742831550372522546791182114454857763335877824719381186177328740132306665751571280720119070437291323139713875108828105111337459079685502225348906264162085358765397318602818552423965388748393795212349975990201544198293108358038161095756440984885593364268565800363506862855337448763545098105784057250574104727133828)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1822452069758609631605758139904,20689840638549794139947115199340033,156867484309427892955262775602414493186,3763492480381408787072150281733,3763492480381246578311063051783,1747855079276757624863980120586016123395594,17530454762476854547553182164081834596341030415,270825949157147413696126480,1034578039103859750015131912709067482209813,1023693657120857027584226200976217054256662,89526610379139208924393833267252526167207373381151,11107099728096193977638982820650152827620564513,20203726352386281938799843820052002,1034583358044281933750031368555195254054436,473913090099949039000690213,20852832871399801869550632661982759,1176142151667820928767489943151653846982184,156867727846897155285511704429425466924,10437957562170899342706317698651979155748036142,20203617472901813588220723578150449,1355804594613169355184461231125805026385459,47410361614598316194374061371507325014896887812799071567158953,760327966080151339481131005330743641866792331318828737,10304672454430092307594128318242570,2139382854588404916952391393035,6302340107562476950673283414510545009403819992758369558284,259945322245334287285591821,30992789678531565876379096182628110,1252388663348215642766907449195359068888848,270825949499359412725260049,252571494337902819915676777259990654739,1355837825962170390695457913797926209593108,304675871025422751274802965,33650104057087244508950,22716853391916786698027702912458539,287123632921345231827787419304745279277,696982703574168042788610523161748531224367,17201266161328360972485638054911794,696982703574217560394166525173456816283447,4413961343039824602679835324538999616962338868323808386879,10437935793404823847788996876362874633628294981,36159244926871381771501860014790774467218607643753311563095879,538814737303128566913334122455995024167486479441796947,162183666145628870042725544627421126485,307100217017585012958994262,28383405279607172929218327810627900099049938038710222151363977880735227797,152878583367553511222133343687743774627,232516966478483510289562469873652437660200740146377436891235270831711206678446,20689840638549794139947115199340463,21238995457133071949932150584340331195091716627718434500179535969552564652896795956334159425872339772453348043954019234947038,1425324857629361155390662514712333614678861784773756563828115592154891938697292763880129328276602191462084517814751887073990209118207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20307500675671158928161560158407592227073451186149320445983212964360636776610574580812980681113186092159427660167668428105118449867089545561285727087114948125030710183811565627863920150918126867489957895918527907502335860443589520964244060953694460573525451319442627437624907274216280953802332226419071343588978736811795741777320259278072780620962650005399706158603428110768321437469269247208582263062004067451347201211260861161895161100140048749106424052893191375205524157597390593661024529202533565447358667883673142003321232060903004956369290626181784624418454551782663438948701387767458120943368566169985642854181167179190113042529600518156540577461752344871057629489728926203611690622536128079058227847783216334581140557522710124678383308047487791874821046795362317872286495234000274106901028343102620423193509367442363990400110169055243540680102165258934151175379109919659827545174131442923102494747594828997937673128909089179727570451074050355293372687106303253867472189609249481568461743318556769559613540533960763653026568820791510279238472718714422344570825294857036676689189647430137009970579873001338420794738182377347378573299280623822321416954964186986026019432786551982778519105188513941838891891866902852774038408526835178115691907530019262011279097411688446091015807826281846134305993912940273772210518424271470051942700222447335319005593834020319664720945535808766053886649307180615330385136747634733678814208122169589387353368714966182902052294002510688292322190616257489891586000390000181675200405841117252559704798313324313936047888797953540441217169069960046132932065921271438502782428695445797429797714391718317208573928032484318939784491918879492228569121340295265616295193431634159341968438999798722663085746903607904192969124098504386393498376751147183944908616753856649891967453243332736081101653632467568413286510855240639241985454607093382457286592720659736603380928999379163695260221133799862106908253586254740739187597801072978855447434726167465339207856041479758622305484395131993510803596455295247249232699322765403379394691151940472552917472825510213253256787308682603207759667373469675288493089240419333102167090954072777561791484858984575650781463517703049165565525215638344859560449371310910010371067100446580656393458484527141609540175193929883479030750285726736585084479724556761114879434371527311079192907369271007327871903510078154106760989480290788109861580656901522065632885257017932283759623249351161854691029828450836171833649716034736572206817745804064465117090188909716622109738890547012270902123889775603793775264438088803931527053186055877229537643811106023982066583792443599229883088994561621332586001198613763436350849470872364946009140759170306290368782180254669722892659887818979474729151324270308715834979255659648703738168920622463780524701211398364164975860385855173986113158578990893265815493429425174654726986690682634457449274960879842522683632430460847907842933629332580005585452008680630694197446605105289138278578552079174847189180444038403802872913359202)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [66506353463810257376816134450986799679755449737261,2515714210893508695540645896238,217632326569458311490052143,769333374909110297768320319007220852044211678614560822,769333376514763952062525185197792567674893707045150775,769333375979546067297790229800935329131333030901620792,769333376247155009680157707499363948403113368973385785,37340155633507915407419,36750166096499361030204,217632180797128090886348861,276877220524476501689409598,19148862829526913631021810740502591,308307963849053923833487424,308310325320560923475386433,305891440447448977056440386,459410260233429169751367747,18661936446234559475358073909551172,1257880076069948437562737532997,2169098254481609867387779129414,160191284693422927431203303131039866951,162184477422205975480976411516913459272,1257898213499882221279385460809,3644649025912980940604503007306,165508683404829534710952817289055576139,170826001046115568058140974776934080588,165503490523650002418703244376164409421,10304672454427731124352693495111758,10142403258357445366362873000665167,10385831768339709429784969992773712,1208809258567712467601547178664352701620305,10304702158946406058651975116922962,10142413171556249846133802480869459,1355827191813645970227963049278296416723028,8276074915343749669611879468179541,1355841817297328231272190839863339099234390,35049241881443711800614141754646615,85080895838114635157125884663571357784,8118451349897999212357346960342475423328772185,83086648671663730686843616574586757210,83086648671663730686843616574586232923,2831217938803525659103584493666156252163290660195831107925027140693149225553436766,2525696318617298680638604976225,2466261898843615301426419998819,422945495993118844468254565022793224694032627132519279674583326821,155537363788557407972016615822722736231,568765292498072773884719611317833716614334902838108267,6866106871407123196603442947983853860703300787667429269613,745380458396592631766509658840703737151293982303199347,220051065219660176806256857,20203577850363389209749064449302746,81853548186593037870064481060550849173017295069455,6302328118864099899478985601921067644848805104237969056018,297428516934256595875504403,90989360999756700030101523433663212795122599731476,754362849689964227118297815938267477721834624435822872,2314088926490742299400964693278601797706009,10884026937243897532069148304969246812118622492,155536227834958226868817051710807220511,2268149173217337386396398952736,252573928345897501444495918435180388643,9024387426292149115675112204876121785485342506050709397796,286549217611344895998042406,37192960029470453768488,29856974740725743986920746115440938,65772614225492192036158816312672763367331555647787,307093723817714255209832748,11463966107086838174090522031710536336195494189,297428074212398826846363951,20203062803226303089422235743166778,664559417718389227868379368610679192260382278381347137,11463971551604627779462686693076286362866393420,2525669720921750189604904673613,286550102550648480237822286,2436538038388404773580211790169,4961049840438293463024773795471091256719016477305817809177062594453850,299840464966534039955186011,2060145019782139935793348878684,155537363788557409153094671480452161904,2297877871589706013921539563889,93912587281869161944259190590891548585737495421304,1290475032786872782940545019012218242081197,6302381995660458465884162262558740897906041700535233323512,745383383629941812760632113279042651121796850881143291,11151646766003226039034624531888739053463020028,169496854229483043061939053070654448127]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28611691211858919113879111651282031398764884323863707415997604166313027773949084279575534591677154733391519056043325157148059661171782629055073012689427524675585506132084428344235579615127042842362317084543723369257352221923391658900558728913635291572739070809754420910632043190160625473471184669190335455523965146735324282906602094048124524933440490952739202618285604207239876813699531528644718981009901469518873203654584525387810156834414967270525384211239402304858422345947253877809513507164466895883785337901291807041320859086943551629085335924082911567576258583142603838256200169418736791830286493128818423524469484096464195520056764602361651619853507643015661682398899632224001484150775787447466087612251462981369966660328946191611880642376419320359839270357040394307024235655521179058435679761014392128751058535332163478762536976369161197656271374267355263256880270581006433943823667407757366806816377736944752276349199473231467676189612821226866540959242874998560706945893367514646793581878303995925507451489706883791149066163284152139946626026750307919481588888427903647670945595537355006221776961712009867444744323487865749056580677418488265233575568345961382618207893443746662594388205937305738778352337017959451897055448243461257524494879801792184224178029166080824129988244813186588754196108008563773755475918192715635059292171243829536017725169593972309591766839469913383969530664026264127872609871251184253622809268032562024968773973782044885966103451580683041702540243898303128753332181807863934688414295937077563725022285188759172121835991881568980636365027932590306546977246629542065075698263735010022027221047811259702071658688358640750887657838457229960325310558917598733875784052004478052275164547581302314379638260500970612270887346800545443899536453675774326443920321936973689295343700572627490052771487831441273303414841165591175379016313861651488200851871206414063600355195721283323694090967869633163316748205274241629430522752665754098269612806036948253612792675699507532810061580254951688615491013682205821022002982670925071511350785414337295460657541797051974972506423655461182923343587109509169930978222851820849214165188804291032823259917903635169012843926479082224291041630703763855624721583277826890046084811265780476456377363689209091768582296936620271308172344945382260227890632953801243854458135572177029728678745337408257754434024633681255489604988679353301215699083960781001436806304987225694052060810253510030803703313767152094871605840330069667055792472291939181499415442377636782091642087167961747822866475629070075049458603635553516285607061054033569573876976636509452140814266350865815898958416825311507284697901363454710392574239837291613094584260853513553996387350085818959852295324391553828800320348032547961216676437346123212565779688138198740638833471396136006147682857072513877029314117527446655671489727978835042511454891402186648556464267937156709316033766690508689559260181594807256046401013319474903781076738990722773958266281308804854775219196710476978265238496674031976135607245701701147440655595539612432014125868152277306017731475621677511404481905558312151067919023335513116983517347202882364526554050965931391605290335281)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [286548627387671304760992265,85080734004733911041550745019358290524,8028883572447777348163918006918061929118507678,155536227834967902260249052611381699334,10385831787687245000189298854503175,62271963551311838972215104402810247482402209354754741644763913,9024387426292149115675112204876121785485072290073067561739,696982702600533162113296851814684260573965,36749859820935689577233,23193337354678482199376564172113152017721677115548167017980863305321308852749938664210,189999819609526126287909479810587304526981890471583229485541634015848887286746624460792595,93910044675688645284268842310694229291569519698881,1361285003911569013505171239366139726930882,3723878398533872721526152504260,308310325320560923475485637,90989450186435845987719397835000312893221753201608,93912587281905719690060125250666755497056217080787,180784176036588914836150370941794526165,336095397918854265183118295,11107110618461406951252111665066303021599302616,20447016290455841378974566117942234,10884075938569591672701148193444726597131838427,65773238673577017014993493517557076227615052997596,166173459780896683451999504693614683101,92815345651803101090965095235033084931176678728683,745385576016485431128278276672085924355262810541564914,2139420334092844190245998306291,2297893584083135722607916262389,1208826541371472343602591231437376753705974,167502768866715606147261295601824965623,33797804220431612355576,3464669120166117455193234366377260384831169072280670366983128575681531,162184396292547004707944552948542612476,1274160090313868608732950761117977373451262,10259589728158810148937298698271713005307307007]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1125593955301168449396757655721492213335219054429660244320662974891527180885458776036178278556797732917680716543963449175513185965330215536603168286365418560117314910452409213381430268489371577605061217386296008299117912042242495588120632279770962667259098519369582092798686695882239672629431919244479453093000051969498357235079699498418132347141533374597027870512997126262381175441343983014239139140565483813006535792922157398849803890347151331500712400290783167209763583479518170243829539106007510639688525917649289304732856640189300114985554791140003860822718948999796500752959629468732879184812679327051514281539858021628655952667939221325332112872751794964056925657919357748440008300743830889977633949525466798211289405586531526939519883771906721940325155680403716952127117763313938710627456350794309109048452809257631093016956341067710049358591373342625206591454450169289710562242939849738157112520001557586604208700878910209005629122975552146944491025698382828329803735602900477053316969908389331154755794565315262161038813998120183546179385932766301385481113009369078426185049881494921097776101464240755600509479284618200246473524934292505285221860015320700011621512993931660714701007281954668588782099107011706910472263514950697537973886376450763511539055729841675071138960054656587585144957028066856566252745978546410847850403631873193649830942744393580323978778098337721898652173074448115357594040406902455957060036783978355522809978675326921394632129066448946233117595985976613205507296202922428748892694149873516349925455300213361506034491326972650447412484185865784845058293111669777045125869234122858861624459851781326725565398678055781974152341989234467359119441994596197083004041389376079469072326663002090504723194204146432385003638778933013372007893876238503658028376983914948226824788859763369317913034563793404684294436958229104804247090282890190519267201275144002740239070963901919947377999506470294524823468348320467037756473096303580683490781001126040756709068361632750495634605427181166369173617937568318623545746760461925245760113803509521159593195544961807521124275616589272038269417708746920815015229781074927727772298002019747897633617083123332609838288638578106688154646655235794961578121960846204902643028014713551100831611599630032785944859970322250431874072253268009374625906295015460925356579155809636806551434815159301193043298202113994644746159095450931216820528274512559117308118810234618584185037195796666036875319375440295773996995100974184909227498457379740281059470125426988604498260487008655111386797077788303575976625121801283431183725467155409476044491473337125492062404386283335358913974177025189507852903503692051932429433825142377496386622546173405767551994964660697330724269499439134706432375183393739019009969546874716162495060307647402774641699498062312437257462545983080466234207335213798323649554616802702608126426789195048743667938434490651546188546333)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10214906550054943382480309348584960171752170496,6302376030178737443713528358466877579082981604132055032838,422945295886136763443848643683869918653019908017411636427671348235,15603927260781410531929712068602603419290204872670480064932000602366923419270196929574,422945295886136763443848643683869918653019908017411629830601581607,1904776276950855777823451106680575079243816021024155079727185116137741216998401156,3464767864098824435700171050372766261426594688958845043907589720417446,11329998273769373513726959925241041835490026666,3464767864098824426718878024351159955829287988340453988845365486331054,6302331112019453153158857243401113726541070754347129677124,11329998273769373810889400526731368068141262150,1383073043468622901684690758219722881901901,718443523547847454392939032523296751230839962784638286,3070244840157410102094338925904,307098446130153936842040657,15416493386689754300513593473181012,11107099729425665065228697234291398969770255702,37488107697127641097559,3783299521305176819833069086054,10036511498106285177663404408539437300270638441,1263270388335708877114534888688628291741037,1263270388335708877114534834645432763295086,736403186596605101537315603897404140328475143802856816,90989093341833595570503628953021215202697568462193,90989450219102949561256134289119029401571615712630,1822459324789465032247671530872,212686864880023668839024287719929849209,85080734054267234994841383487504131450,24340010752750362258767647353644412,51026168361626327097217266120092596266405329348075019213645207,745384844596557267524255710624206518881782112871654812,6106156720300499441908262744357930065249213727007068267940,11107034379256586033361902234595493069436102054,127827372120324933912085534454063675799999251217606910379051167733789852469460439007143371,92816059319229527116260257928587479015255075890642,232516856225862250123794713898131661662271650002674113109332705038050065294819,51026389085899813040349926256178685191849498012611196103566824,28383270407470632317608622001306848715524638043853228264628417674672514537,232513542619163510451765927611569489826677675527592496734593846861857039492590,980081014338009270775502183199565313877489,699375596081904538654738816908649720411922983823622607382075614708,20203617472901813588196528953632245,745362920064707000909761743681128079832901393143440887,11463938873862281160483738766130737746697397752,1303830851558213674053622455030181592072601356526884783686281413523089663032264759976838211071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 261120669296643116426563707385681132300898330296522687291545967828615463607460713601606751033433716441641895909811873837292233291073974192297634895020314651133966418856570673640117992376319101739069826342444198357197237398707730171423230168983905916098334500173784430763565949699095014030173047872734802366259942930303409375399334442016516477961017640373809325237813838718002886975418177229535018753130807302957080407174397529647954601182306623447375110433756444163461804909984512288034213086125869039154708331947351147374714900324931723412666783443971506254311816826260140652004580401388450660921104530393108627740233712909390449535383610001160827162781871554921021868644121337030466761524971244818968605676063927056482441770150614971994575966323058800231847091459399763860402346940117063401655289775834669119692727043452306969145854713658246484408800050926066315984033754410038697616021774868044788450730710431553632929536547373212623368725065682892008470703407209479772946301525925011076325539862542592831931444757244475496517030295817835716535592731136311753328049570637543478567922832174115969287083066995509293310271142363803014362530580252048723932575817581051463350239637991548824305981741260174198972433841073907129365214398985944955757550573873454991203694493986291062726068768066731091901128402866764887307063669527191895179551952482294036120553168353997777432360304888648084048274577936965200569601237163059609881418006610357076371787544537154902079624815407778553545310571340780229540431293036827569232148404342285390421244162785851980220932335060121736671596717847749660060039426327829013439065096491706298934550939863582099347212892717930606161406973419653240142266862698933151726571480481970965811606800777412595979429091412870632793700847329834146082133429676369683398685484125064731967597764668188191377957038412814572729830795858015632357818383767570011051696079317655492070943076292313972551773004884588031431882373937799343549624129724919458978541444758870578187323903632325662778730880821493799652441607007276507098737321493176057823837171144369858842294609141087021967410572569325597029265136933074185717257179462446670038803710700305149530657219278419801639099576313588065621052758966392769164892380992921093376487356153102396301826216215972923568657285019486492285735807383396663845544353318041823486103476920862411072767810389143985675256272509021466997992534102817593705794145873866428763623933452131250626315196526447436101494015567862322381286187891388998321472067273971481746263245264879537110610541083849274457412970218282428413009211154002104070405357044436636570540103364911261573585916793719402045485900192415831164079715921636685506005375912655013298041467605057371850927943206790483528552903381590612959365866705930880846071019786991544056271918780237167648584341783603090028569971392580691968849671585747026905214121145783621275137715367139969442146633740253497097696199657321272634528868)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8578337504905347704546880012867174987611195044571294622346894795598317281510154463854671768233482,90988870247249385587947681484948158321966448256538,28383000808003358209444082594753598962174323628140497012815739331153929755,55319334118380539562524263939915017111618750260638819205715579890616213791404420036770758411238768483220809754152,15603905024177148306147872317434936669090264355091703184030108354914809353334887982646,1904773562521624549090316444999381917613552214021698778852661910670965581728884302,6228780318679382859993376290756743499294538820996440172112,2466199027173480712359175759466,1355847133884495706830500555033456481543789,2297839180207463620469697586798,10705577390927631265392114112864719616186165050,10705577408211002843594454095353591315838707517,36159672096968040818495,11107099725436683003659314432699096903087433538,769311085983241372863890689790422453300590925117826883,2525695110135119783458046682948,1881894954818214500703236728646,93912587309132961017588138003563347513602393909064,2416730996874286876269943760713,155536227834967902260249035019195656010,36159244926866996552857131261229076128701230074055905687840672,28383337886322523478069082314796633796899080992079175341934307289831745506,1904777181576404590600848986466473672685920876679746885341260629498696315494639594,65772301927931174235626381543414872001402403694575,761595243722089827734134811861491394563478330084978274102083080748416985789982429968420920791267136448511]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 718819366369490752982294561985333282794800295127572671679075267564831808490477038333122161505225440703826620791514764108790705957105474171228123829277734729933509567473687588573766110844680333640367963880088987333848275898755222703532639889220485664490285770798973001011324534956657006499459692240203966597427308429087742629538375540470788299793812597834134439561902935306012039877848712805824129403405954454907055659548921420890178083177318841550329970795266848534839062123799891561675209101039204918750260177000950289153536539599693440265095477976131191324115635837523519334135828078420787968397110095007286556122446022231257676077202032885158601642468984118211569701063443166155248912519646496053959103725064778118076673256330780542643803424769092097945990843706622992077403516898823932644788134899498350168385731557997773260718974268006986645665548753210049117919832768498818979502150749407652206223055271732251529981324247601255504604531479368317628795574762784263365341020613032869483316110333759306420209978854071149768279233679109063516538274307340832319919187390053603304252199096589290179273420324949189602869334310042850820088376437069606013336014022015169402926202825461360599791204794959177748052170042908894204181676792300380804074247748593243401944922956706061463445737501681041586832808165136800958399048941332073589630196101748757287017363918268996907726577274583678548629343948199167842236888317215514081362446493686046439811854909323894958482926379047205407015093466492509015263920258907617189587623503255039948063062013247290523824498172884000927236926070243180438991517626422872391147513836338314288475764780773422059971408884858891696082890352918287612521316444518844114022123833970195782911569358250483506348632453155762631219954278645997192888993415830159884841265690775629920759536331677842584332580405785490912818207595950682987992285886837857407883026573037712947946616768806884853507439718578435903870183550586395842860291614447332658339570811087224345626121520728284419092971963281377645765754567771596178338103695876134652013256785721053237788193421810910368373577335322367261352826660436591259805701762725688640342836815152816019913008770526047221210512250217816710545680986191092275771413211083422301480650172373346913352415585185683069485486322310276255993327662214330192902031283277190353274450606342687642963442402642717998348447547957309887527954462551292458876887236396354636000237961307643188541554599322019709556095481318123383570718786201374217722028760674117953471739244055312736379382925764938814238794310201318172351620617019782853810161515560425689985912133447921063411852090737118108505625204412896777768681167224458046215876722744975202031316892802162188567586673055850611364862181442160918151126295920110218281245777886983390417412104683321846170565749695975497143102882924438595051324302029350351685552675487869)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3464721778320722437676279613617382020954878836817332318904044632320103,3666848958847235217732023874413960951862928639337375431318643669149807,73926506804749495293337272144682156658050912509263289814132851,73925624042457532147562257729320547192511070508119734685575289,745385576194891362805810311523629751227953628560631981,29856974723800339592255804840257710,296216534440894433933950063204316561585255524546951615234349148349,3783299521305122776650426034370,1306838495002627783661404677102453683693765,40639909095752979583813981281805599537168604291507831141969204757972330699,2505877189469289026188574599372,1328614575402279012297484686335626452805837,2297859734160060405607341795534,20852704041000724124244798374291664,93910044675688644148424083931975215810144726067410,2387028896198043255503705385172,232515309951520492881265590869256451014683013577071031835472379337600316385500,1904765419123287286197549453562525340408348319104689621806069069276974552993147101,3464772801014230910383045084165804456563400287796992693092877975071000,50624654595790076081210485991175277487156273980578292618111260,2139382854588531024339027536210,1241493646080764595533048503130544547866964,1904776275956842522818065239979827388205777005378601360701551142779351009275586937,2139382855178916906694038694332,232516635369977502902263692639601781429174287290455791761337469305514665880037,1399406600569362782052313644883595249723881,748378731548112407474945139406019847091469864691968492,15603949495576420905097238726016419773650732735519006862701681229371427178747360356850,11107099725434086815611130058672415506714733043,15603949492863206758714164229753361754361157148555350871152345033925488911723943045631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 866350100950835607554758810016256310578158623648414964064054180728267543138817929236343749501821868792893166749226290241559909836456125676324275915519903815909838856004367157546310160953174590854361167657182861116742395914589004415401647406497526601283027055489296388789540068781019536520564554740800361934007251442458574502655058186966424716705176558771268158912154390375431453791110943768908552406573523406015917127130367775111081527741179724383453017587475961403539116331662480667710590809907347130617856913340032550142967052830526394426444936385467216797492129413798434525590421521834860609152007608980284001475298576993448535000161301893765096798485532591917214977346395430772372431881357516791451539937463916113569692798922926858928162985660046654799312862768697036918131389119231025513572750067686004936768272538711322002310570893503087363606144079919378635401496800340663388834454286354508905718816055086471299054585613694316517745987774145121892858745912930204303018563567770531001680261986637291484654149293370190189790339356499358655107105110147223463852559775683716353167830069572445943529095667636512507994969791885896264800797252824996922772014068253231093914481712973120892912120827777442504794168673959911490378541027982946856652153388369771238701127794973531320630465724696784464203492519222434112856867234752715466827786398346929339076560815090048190213259950284164830728720908511602142324289788756432570560200984925705128875457217848690761043564098941988325427065646629415868830100026523002274617718726799167657909575622815692094428532033837821466824218909018021300380327508000296689796722621463609561029384181742260759378945798499690056826558780454440432435956571842900426166302193742624342090046129248163309088925269927487672546495135776786284608450259400581780263116268989082947964949346352991026068154574016865896745927254439141318997835348658976087801682110233190366896442591970393759825659481963650392854284110522849562627760499172346945059150608934305397487840565458353834561110407603863226600926449170334774490280840534186802486644134851162631749912243874124666179609651917831785800067594442695251768477504695446706030074995974955900442119991980538631437535252799186337022936504637626599266584487242548530255609786531887789047069159779861428051503526459460846682865807124578532697793637447081496398017051922925370252338632530610807416072327253671515359836661995134756667271160570779883673560653398346557164064626531488149916414840577203411427292127281553686716500812619220111383605155354363899822667624831050406405413450081837435448218017711237836148122961664407408669505890290490026595589794105287304620923312239465138732882809998028371035329969345674095647468822130847185254626537261332715068006511303039095721973169736839893208087613281592972294697928547036759198248168769535009240906976517300895066891058559957731670969549042749128)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [270830672514492581113637615,28383378341061706897248985917920139330628074460423777880883897869976644411,10348787244496317411541712676710126362160835390,1904776276950855769595928197462924227101644083109336280571092466843567680153103270,1904776276950855769603159663867366552032020720975811933521507680157741611882556405,70273840997173474309910303160946588726516048392193971830875139852369879014985602040553715713256107007]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 824048708985679129688710172643614124921082156302048317579927573518940277568359628322643200431984332201550331852609597969389681294544374030059952564681676687260160850809823437657678519595841324524025895879622177285085155742885004214307872409658116039751611816822334583984087312294007800047810294853624358292529596211620025119751968221164841250033028952610070998362815476786217907958021549639356513300771993551650312996630941126786233231574150672285630724651466422868088990995954179022469293836342357158603390913309338910838673946659353455302230805460985116517199209418232197588114002903791022485865445615992576840278749714777706564722250903235454319872869975925421713743267474905963574903136232169068969476391954230543263882638017385014688680155948057532892785596761232518405237876154508716077761012842529019009571963423972363494048494517569527979231344427309269983229257259084956686488169829924290196831154670801182389238071593130141274443176280460169265395360371340499876005169793157873134590119257885575568577597541767568044063036535974389705017133190865979799098140254984006444444259969162354002554037998334705750166080468291198253238493394223906183646818266722939405165012279748857377007587556622170022583674761291294510390272240111970078156351160681616343685219124773885951225045844394970800804856260141565694328819933593082471505895714804883296026818266452561318062973407634547567961036355106262727608462737033739492594154996973434620572251832996091515176535170144574526637911359069044872383686325441175934599330261349047488563272884229174440203674431600800438670896543645026368073353313714882153556606730268528342262687872383277039222232063820038507876697572110159267789586767716674194118135343411304765037172750047078194334159233607825819728071001484348917653202539138937080450201819603167770944127523780095906575144727420957237039168759629422584033250599575534100835805186859231468696826665191324925885184955007025332244984323771418562538911592186453948164062220302837334661683997550701168627629040939332112076282741792045093414927191228698207040411682746722650840742011747513629000333902235186615422851721404878564471691162998035909460796580177266900386313551418665849566906677330228053558854449263207857381891386060837349978374319891432664642504256250527843121807099215101014600341366105113720150652228642219181107971249094832069832887331397417019296337125732998168280235718488201963372964587293977650551231323209618690792785237995870098177756888348492177178596284637724311771171239998384786503653396488314109249614189649670853941829284231616552526812755121265118159705095345954277411563679435470406916628541281094948877130753532494962687542824102715574619863882334578096441364146728070060952882664856257633246863457604944776611046840469278631010027717465677038590910717350277038002576169614789400553095840020103585179304039121015814170215370438212572417397)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28383418785908579544283152859603587513340636877548679266464625450384534632,1852175928885474512510006209651,28383135627484355784725166284708849864586170002491273250862572775502949561,169495231408926528668633512488925277501,422945898561307483081268561783186028429396264199629586220566097355,18823957992635425298685299568192977,422945295665301740286698263197845031014939837397922448839566863842,4044403422215187133854246516971948711460350082999018848550733809593829,51025776003856845837371567088998740801016299055518360620412394,15603927260780968712323730803917642429205233821858542231993907094976499332861343477228,31288920815652421905901,51629113479081889464419785430343427096351390904438589366906356,20203726411630140840289755427646966,575683305482240272824803946347835825377613614047870247742316835998345256594602077716277501496497210830335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22921063233275350765755688181106694808519783379472954357619533088070847052299697803207245231890350010487916413283446376231085677859785292383463432898056270869321018441657838657667618781625208730940322694607377117009291191655639114820984078093265913725677072079618670013638691135322732797375917719873657032830169568576030710227661675470711041186885836988974745586144670469010337825750223446009188005242906462483704950658536262850614621697876384296331442783363042553877015323244428228294763217501042279632376800589963478101314573052040152838183757269802498224480345800793121299657884425141637104316532366752827021470254565754587407410943477555096955315343416918684069000905695515519512697570113889376244522000620584435633824187695686787581345103672612618922698696427677152466432455398030337939063104960160494567115535313814137358810545995759444174153155600562285357033473739326709609252637531304190805648790015234144435652176045747372256287883623554744789535150068375909944691764283200962933361671029979765231487729673656997463472721653297399939886610267837779671439750725162199805411251624930457426636261443218200984543604174993963020393817218293977923803457393567308682266280476983329835354980548260142471925278024700686584716220581916505567231049599553356288606739252006441517405928344042942680063842158330772408107104303784698620034724000387848352507287868508658653623315812841056176867789629727561416763207179885592792546568091521347730382259723502149907409469257072969083946942264806562213972939175098997570535171873443578759375633502115120522527098736361811558022147334678180340688826709085219569806323726980808441864475471698269817907170811787361832201603187461432710913637747839290855689776757758283789760950712063559387546373310166468811904754107486898958600953070628382857428416115240868524574000101210985609451694583319576149394251916998816646237151150823990519145174414177452646197258405178241058374300977373019280528178176258639888364904975806084776390170791377225024150813796527080849255181162965419082572814265301850363849645601127978346132141934442028419653812330186877788143781929306824335372268986315299159361875898811448077108172127589281575352544460381817934246382417021244508030072922547268393911379606882703611933932286800020155173348761631506022647890973251663533396838524995684425603725267562139379259278038469985154495895315677574858516801406548217748581349794867630196355693040354633084088293515491623281920950852560266289224349243713371816655812040770835079826034668647449352515334018014979604177784610784309155889312094570671862869499094273602815526882428184734865206973018668228166738457045307884761765125525430965163237797983403414477867865785503281429736155856548795351471999900960055180091673921159132016575164164647699653071278977292076313851307986639384658468011384978580484223427835760361196330247026676348625211399771879956526284158556629910577681454059952375051237515189227795132048970388600271668016)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [156867484309427892955262709609704631904,1312253104269812839765021759699869505302417,51629064268593168044057811716293673862659561761449663748026282,119639120253725512585563374763796574123,5709671416650001182430174320750046927195123628,1904721992009544775340759269357795956081132882104272408294837843603434438677933998,305893801810840989211930543,162184396282624139956945904048019222452,1388520222959692595656057750423681348808646,3464748106393590531127143158054071208957953790556478338389567018545146,40639909095751774184112376881060648060671843448144741558428707376064573439]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 58843044613955322440550467047103016787979359131466274884211267538175859565627410334766767964781912326138532819517030349007758959324801784595268468603338562730154067493961635884692803872778154888029694186669580402064943946751394673965206089970371021037155562065565616186557286467486751552935858953370615827001156585884047624079478023504328495994517097692307251172526660985572719000419583034568515835812676532364219257126862882931222233573680361251248679782130597044507854398951939736180968902846683901276153906153221051336825833785226390948054462724695229957836252332714103216184877851747579807156332039169498334222145665936374990343435513033531540462317825242138515897282579819599754284863938305744535275775301830579902495807105259548878625720505361884623256299791862832877860328858400568557817167797754478562941460011919198029880721104782202599109574509351662283462363579167468013886705084515107874828510619226440684097391845928090462696144367052617550517017729387310756182008260336703973006980634683022113094593902214240051205767090503269643341537893290396550554397866318879314501744268855106408617460300874388516578132689797566125490885634863965169630626782487607339301812509239422635196116049202798079976666976192087629861187254514288271169028471481124320564454983385984730633119270093145376155905255939820975622938257271531509556859620432721343361024963826395288869212601140076951966436606048420001084797526288941544513146958241066175852500914058649615552477829261500789815738021357852241119127122341242090950534443993888599016621598315840977398285241668678452445126779612987482243878055486462128403242096536121910318016214740950570636770609065027874774618122214238995397389198291111986246994053655446825160956316984137033295659817148513639091687704630546409667025132758933492212006686048397261702785504797678718774124456516888289271176085824993690541765350166061875155802029066874481874767083693858211652070549607005797400981750956514249933387284776352400240888597636219830088802027210251821587197155863258658954844256246478007553788078331478879244490696898588500870085448286000081487679547919898694338607536101798155889812326287343288751409301955338916061766661157522511545780787936071439729173097882667848158907075682250078395904784031246733216391744006096485792832229113181159232039196533971150619703620805429557904517032628242712908964602800734026054889381186974394257701176638334978214084212516365233165739899933834361622014419239357326658311784278278900196564109488225222962083053464558736939670164470657419268047077507971900561725483473172527955971136067901539992785671223126838777599800019479956131898196155554683891862777353487000339933296468611004547289417377684814800594047581183919435186348620798896363940653110060432551514294303279774265994592109944236141588558403033288017172668218706588346899355943560)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [957902526513602426621302833593422147348416347939713065,302263925118853128750182563,6302196416374713380948167595997281368480085307218602144121,9023872558990013642954920219376562813418910072580937560445,304675872952972190299074942,276876482852898320895095167,23041778053987071111786897221497217,769311085983241372863890967088991253135685116811456898,305893801954967175353217412,166173297392874088971662289904080105862,167502525319324692124102191981284438409,295012731564574972805689738,20284846164660682256897749648847243,3723878398533656460770491019660,175075022477890150525803254278100637790712497060797548260186998774481599593225960186229136,696978714916436845672630346131976739402129,29856974723799454148540266781782419,20447125209835894902472200525099414,20284846164661863190820631143330199,980096302488508807913807642759887532241306,1219710258334838891068355997659837873009053,103776518652590799253406737042816103992466784694688,28558900509164714061609924083757477,282307260302708494266796130059843261917585327786826777312607986578722237196269872193766812648290727168085058538188041434905653758,20852773435767116122358841095467519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1209096748181077284551790447841233684393237093062915319261423679365524814546647494998503597175739345252195225782427241043944924370446221839078920736869834998713003963074966944124003314326262914224895909739655043928904635641082819328581973241709372421020809658623225768316119128003392579824081981339369114933355502078202595398798577823002269837261872841851663916422336808525683430194284739156826579977508047428258191602843347396597230911254472076352626837382347382383269109763036354943568918982214408905358551170920192031014117111446745636344277181496739654857450957525407564306473591377323822514563990752644429858632869107976363761116086353709860715870606065445486593289661442537791241210714072034706968817401569494278172696926375608642070825860275594102861320231896508125061292016507273255504546243057760300797350896575413723086110930346856915212593928215894294756413116588281652477393585604534579448177610523769881238632466356560474906675909487355819270503534859382476752173109086334169620491960964054064074209019681443257512273650293318922045048325298645370053451228606604356953282761694968423766970998256935145183451043405772065307005572317457067832339712573334097694603595808864053458812447271354068230672553280383084247854045066149673364466323322499212711997011862598046871122338216267598360321485582240794371395861715495352182109907549762375505924346542888723250643020539372869468207228532567649716735577735411061132870863437268088697886555213271254332647824008660546142532804099341847396338382675066852255631972193950895470253923039012416994551334625984350582794299125110828338021526939689154247951247828768091308255700053335925097509261361954711924531817175845071030098741016450094315616794410107165070043043143570377596355752865586100087172680770465001797795638498153981887969441001473832700033058525245243694399560692673137216719584939223738124079959118338835888483710312104791837253778305741883241500700493163882051650892691417598288202336681022448760461938091649356522632788750305647348643305561429944636989258188503394377693616940924375596081986643556117993853835074502983964460970672446628756321611723207373379586407908696534742017373537423412932008996012820275208630422859641202631659956053313163900504124859035882802820041631836064283009087109417159542443811711529522479065157850830195216753837104089657236875370139562506301503136692588488610851831829525020945117134058164865706119562032812580486663894186020026928345244115525792571134282065044760788299060355770856552227194783853678527134320178763810056573696883107586812521175398662760427749505983651126823545636677165430133872611603184724691902316638262314515566769640429626711102714474787081199399613040490356274148866378926993504880933822581011597263329812860445371456737217161234157168457117359358713097524237421900925269377047096862603385274340035562761606444019411916216355950352)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51628966332565355885828609187768565164310788766947441676038973,2971186667128732985183248462655,2466271569954772120498770588480,286549955481107835790177089,3723878399419406447471489758018,2080055731869835063316161260031733299721027,4413961346328158636167356228187971197130794858646833214297,31584104822205691114330,9220031987490096598146707485251909491881707940589496120162,2505867516734332337680407638883,46408252830416905764208795625849718115499338052469,7871280268180496029640906704010770290138183653419261309826,4413970327987229214680936858495308254376411291000605193107,137757279540889691803220888449577798779914090853275,25962752096817538851017276697523100,64482802996219971723081933598941771625246541714257488814224293,305890997725597805096973222,85080896432393559910628975008767980457,28382569432400834192942965698717229512270754918560628895648271306415059897,528174730681709599561269216942865997509567,769333375979546067297790061331076703608912278744642496,25962682755250377431154673724076993,122303580690350797787218416297498260418,769311085983241379510274364745761885800791662136308676,93910044675688644148424083931975125720559992615877,459410260233473144847774662,769333376291756500077218785312576759425989339828368327,6302379002505105212183683611019170169140403344416502100937,286549217377157682893829066,304684285785520988619191243,19148456745298885701237088378565580,15254154868398661885188400215372749,37192960029470448071630,217631442927400348351378383,275661653156333624854229968,19148377512299782606586272462287825,162184964348604982542801671273651254226,217632771164993844606809043,217631590501355115576177620,276870578975884460879655893,276870579048012423661761494,291386101679582481231524823,217632771273133012221834200,291377689027525152066647001,286541985532819086463349722,286550103253218785179874267,769333374909110297768320150537362226521790926457582556,305886127208628989461935069,226095694732297583520527326,769333376514763952062525016727933942152472954888172511,217628048294081428417033184,769333376247155009680157539029505322880692616816407521,217631590501289144878511074,124962604629010867034767789058711499747,119638795695557772311408586060797719524,20203548089020624844057828520244197,4040853909929104424484141151206,3882397584900575749297053250535,3931915186471990960293018219496,3852687023957726622699474269161,4011143348986255297886562169834,475134411356838901529588715,489641521192214451626062828,494477224470672968324887533,479970114635297418228413422,158193547981879695392021266178170565615,980096303299844809767909050805237260628976,119639120253725512585563348372295922673,2357321966164777712659306263538,11240925980015937127349152324289575357802001395,119639120372582264943003222944192803828,19067327115347350196747260145316853,217630999034364760025215990,119644800021751636673790347000224822263,158193547981879695391588867837384864760,980096302326180187096777063010844485792761,217625095445777018493776890,422945495993118844468254565022793224525562768506996858922426348539,156864157726817950305754063141833421820,154205377147356518125620858905945322493,217630999863027091461387262,217631590501317732180833279]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 91855154947122991960687375720150652017687481194642208824401744644167382076786812729311319720281512308818620210019215929723758739666810700060721350019178575252601627385526976810696272974953629581250445540574221705342824961354859336491692514437698236709751875773620960223651902979639723481125023593502381189062243176294232762856988488689392317773674433522869550863450114354700697072530678466183884922498951270897069954611776316403766634473076261244238324376112841773547373702973867324680041126938943476020722220782710035865639101474697368951023573482192935793134640129325114459423619414990647506565308484912998895897336676268296493600195020470037044279016180373584519358600766625813313466559607560025833192989019955696628686047709577892791815647415383942643669060862643208250644964222077209326921990167162434422067494283294818402574166012576787477766161250834381101318411300021779337375493990679987544712119684441873958510969318477951079982310888930578524434437300023144985510018502501820098088725428017881724526796305674713153958194460285372026693751955174661545071795681901099002464441734235579730362336496699283657403795064624663171260443620878366456073852693734226415498746654911603089183356830480723073020650024219744136004948943825059457645634963729914188654227525209876916609008616289516753001227011142488845884101017731578793916061788644164860926139448065301077545166792978186773769054153307603785128408133943349494739109673939786528160246187940839948855458976836828421335454259427846223915527714085751844300461233705261933996876996125826690397651913295271722842929159033382923137783483738633324923224530415853719262793476804170873541128234542367574495678585175402326380678559972605796322860521439510286505866532499798643450156468883377049734965028814315090342183357348779252058884031671670598128743691026190057598062713832809836873002809245248287815176586793994349964364298455540750176456010882431796391013741548773047646584615851208560097817144789060677362132363025756031441887945504524298041689825534840296540873178457638387228783023241349730722097618764330304419142608678038162132755278604068246059702106625531604014214675552070523747524241601801220222604110046764266144251517224612070724409376195188559877920184736186566340488016135166100456064843974494952503324730075743933671738193220418401764686534133971666314419275448940503987979904762616590805026663391673228222786070523363466409477163101974373507222482342845280526481664305101558697506590467750774265449005387858652938338866155271013913344065616113313910781128046134616787075503762974157943694236035787557319240494698432666609009034985188862100909277977156908496720260986387653135174246998517582467293676905829869587760559332051613173902852616491437415033199506617800608766925368498695939586634656605147817480076796175499614278544210991244710541476351312228397864769384474783723332341642738786237052413928443259572738332351625767039638443786536552984143711194068305701808399024858139481292105078513145160489831321395920664257474778855810022227714783593319730812411190194604989)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [34977837320018503054337,290166990302589734903624707,25962752094399687247816815367074824,119639607180137822701957342467982636043,14604345177679506323814398453494796,473925486438058561535357966,479970115536131707408888847,470298708979214674011239440,478761189788583469438874643,484805818886656615312405524,470298709051281065215931413,475134412329739581914756118,3922011667190995828582112474135,119640662023906837129871710303372850200,3892301108609420022008972751897,14604384796597057030252070629946394,980080350778775910708178893283054107898908,14604384811106233513545798992409629,119640661905051292370212030625057518622,117293535355608633413934345680133186244617964631072,119640824184120654511830176707556914211,4040853912733351847840966128678,119639607239563780586081959359192445991,119639688319679757180272311075300062249,65773238749816219320228985681924886502997234332716,65773283362198311309103615147395362118160777983022,960868641677796419308810436709845262122590891366200369,232510008790227633708588777997777826670060165217759368637336120215027867104306,85080895838114635157125880259350737972,2080011867345974132076659447647800379880502,65773149525048709919681228000285638930854755185721,119638795794606275704866649553433801787,4413967333004820464806412834741556872298597994554668790867,119638795695550515804903773300941993045,696970071039894946382862043457019874260054,3922011667781435754128893981784,10385851581423638838244436716860509,3169280048465509030704834196575,1257883702847407281449993221217,1257898209957242648199701640304,8028948916628433934027781266854173651346699398,1137464807385926933781834296249081950866702354422346896,25962752021863400093065534578930834,93910044675688644148424190318480377580038344586388,154205377147364981344227897870271263894,30992789678531565426005931521193111,10304702158944044785323150825927832,6302367047787533280539500554813550318320847486569824564471,3783299521305050683868794795256,24339961177118580614623372737950969,33945864616759575327997,51629088866347515149250016766078544131364321671292613049627902,304675871025422751275332863,93910044675688644148424190318480377580038344586496,93910044675688644148424190318480377580038344586497,93910044675688644148424190318480377580038344586498,276876482852898336198145284,93910044675688644148424190318480377580038344586501,1257864355311836881521593857286,20284826341901213554203838450349319,22068380863841420268078161786582280,10385792179651207261888611083105545,3464669120166117455193233117519193054155333588947099655842235815998730,64474454428919628852693996208845960459,8118451349897999261842306796686262087694890252,1328619227943772031500840377853984053310737,291380788206617160766240018,117293535361059133459796438043046737720800768210196,73923564006241539368758255084480946430001625410191478002693403,3070244840157428127490381034781,109625290238385477457649492281969434623558860059937,2773053392567967126222205531426,30505942512520507894598563736073507,301058541290275639657805093,696981372966463275720961035451447728977193,691536851607124102752367858209905695307053,124962036622471698514734234450737247535,1238076662218841188254977275185,20203617472901813588196507210102066,14929656102436279525083733486220597,980096302082791280316470989097583236494646,212686865038479993867570992698153219383,7601716694873368767399429117681479842595412318782705710394,9220223587436163480609435984958528651697489798582072292670,499301269460948690666632511,3783299521305122719464814523715,305893211515041628571710788,305895129976414305964143941,980097631310787065232639040787832637109574,341072270401228422106387367953978273019108231053123680496814661302539200017740,20284737160649179937807856760141134,51627593042941651570696130816555453375603259472480444269507940,84777309904430801748856526262032971983177354196332,51629113452125586552034557402489386184821220353416511722796400,33945864616759575328115,36454819997761696740726,2525689066096335495486969787768,4314014399986310145159678069284051194137374772644221153106383212557692,60264590564181568843981053363119035818072436871179212667401605,305892030851352330064147853,6302385008911905258670912520924038994341325830361740916113,422944290961285018659695863248306707555512779828696762326430168508,232516635342978068344219459228711281712425890722631019341281043716027953624523,1047161832288166461840233295094866406646020126293297535964872987202611399397401997767085045234,3464771155509673565229201449336814562416456743312564959723459762370038,51628966353509039724189780731600348325697853153900145127896567,39316526401035929409878785051084741339801344187761399457431583903085016575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5273207713001793606328564110451219653278224443787365100928130503942062323204915534608606667511540865662765316054004400302908464058445349381386612858658080910392293642890335324128789132251313635505225763769150252472695441805906074774670026133308407976534224532462771258035313989274671113070236216075383927903701934627737166157211145131468469742652245815593416808925506400064176488322276442942354273647398271588591446820991735348533329638929930798176566539542971532381956892552681931795167359195540273072416174432477202897959242848300853928946156369314529683509561380244224987279986900701425501157192275230304811705333907478261014071307263159845602561184184613791077770128767777883194872995815339407514401070315971422169416380030859835011566423154514452008558242023961741759958491942273707493049219676838250654431530520702921808787476382776759864947997788934176825073473846216719795865126409636463208867885036387516059319574975033943101444491869106571781265170753533059532891327729477239136432816084649311077534634137904194921916025863117653639798703798228543632075420223457243469369977288738100353786678814693717950721286039890142914518215997306039557821886074973893150088565472468148603196572923439557064466626888470094120220891898357751187333525684342374632550873350420699927826386173372989494696583627171706135404262601077679233282523275707928081965342457210146636287631845780268861280658407105990728477817501155185721097737165664165442692780103538436265081550518120652207677538127376096631406913961018780814593464470580262010096794626038199928195526891898173685732145838216153768046157779690959090416894590376361087949875009994683765554760435873733829773701144644763962684223188037392209091662457651947002134774669553212910730857478489824185344927953355925584920991502244211116735837222034624939254141003639864055639532108901465656131915208577723174442983094067667029943359197072735246098152458350257744297014254924836590618731926651238366329084365188315099535000622558690521323905759655185123984169889802897268970752037139591413393972588872522192684222028644570503328858578914275903829784366817274981735154980843644031890950978508355638013726078110207058132740084016926975710488685308835654558126875769083564110161098682362284920224787411988259328122160722608944068729712160152619810459361782340063804241780723387473885238620007838040833182700886342941752017083313712574233259885903301520636122022775410570825757707835699722282787888770580581915221589267670958133606195437257336275103281525130971851345942824417565631269918718299327682182054802155747759207916437390501200094429013998407488755411059429892018863451257442967196129093246314905609263577488960757118080492392747490875156588908318825153885628936905031224939770599772612408855780850447070625273515332830466599865687166605753765457004510028809070936700360873069277419221707164945671519036717375051518667376979522579112376305603054860135796564950113680030132812614989265176139590847695502445285262378271298570139260420119062320649771158662738995559218057895509326626212026494315659617876076276539129004210715127993106358745360718988519145296104315974493545245594305624296494205447010700154577177182287608256475965138414764550926325406296162560879165807615099443441742051167309965819256820351349801440420224254939728081258)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36750364191114240079431,960868641677720182098805276151254481801528026271233654,11151407182623355852711282492927264405130458815,769331182076780479742507575042437196319070642464798463,93910044675688644148424190318480377580038344587012,282920816586820935652882182,253907698650631608804507435111357593374,256944842139481147785974483799707241361137138307911895393450360972482877503322,2327553369551175101845729851278,6302379022969027297043633295825562647141388557706079418256,422944492368017889149040772293505601119856727846384641635926325162,28382569432400834192942966064181863607185078761933516679362317161283368875,422944492367919111368540071575523080872251713427023759055338256313,93910044675688644148424190318480377580038344587194,8578361954808348056889683322163137073313717831054089328057356146963902145352855201329478017923037,127827554267768375195256603848588705804739648746216937630396013641652994131771935876364269,967684845373673314067996754393168992982200162326001184599522434312449477028718927551927165583117503084543]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11013498541519017527587721913636475032700568601770691638475826287474448697967371513955574044672635205469723781879623760371057359148147881124940106976161356645011245830444506410959194076970074952823339360642951659520737702406188518449813673138848057411136854171882453139096509749002122877575744887566211363641167673418021814877972860485714020050421030741894542107042654989279388891475529816518150259788121451078920250398006084473056363406081174503640357127455241540625998487942031781084960976490774546836930152364513552958158677244905960055213987176435941973999393838563808071703709762970959992780216481572380518201401727618699756840673558225315756451326561870107911593075615277142962095077262399163045948484068223410907604143890524247673299592332776663473476064007262853742631435458717804186541727338787164788057769777897986461705709373448906693999338642956595640818495356364883404915675175727516002581357456708151806247434938593020471975712894349200198241845328633625933150695143764823591764444881924052683269531788280905492871989101903519801683684360122616666304528058494975813896971448632104435878254490294169023350935097789692084989587038369001098833549016173348662864636552573816351631755388969632273602339232596242545370502947555507715098417698190018078910433873803943523576194820373020601988203277483023914956584584849043194058355386649419484545785027886874207891781133637709121538276492150907329368870924362180997572904691251267661267289159486484238904220154648595309353875711432551896569782729544582664489191548949578770232007727672182548317279998359556254731846965980531498560831200767190854264585308917754767002233047465829832349516825768221726210439821701187253133452552152704285183472918595779889396800379073564869108431986762439698068187264571493712731962670011250882724089093637054995215543173722174734654464896740524026253291065869440211091716321591172054819430954356764159937611345636938022458048542667012465249714373653385256155898552436604348650280541532300628719270694823844219103318863001896610324029018623373468898667954929113948788009838029232770123950994440039375297850134621709218961803178877037220464283539297312867276340977842142729436312663572521926686068928464493932458180353220283595709808882523932802222883282132248014162713448504138462379638256614148700210064887331509393629655439418225809117500940275426629020922169524795756473136949123243114026118081034703636860850979846546784274581209885802521060750022989272184145344721598820986233487406899898133118771142868689468050517621427938338733817875799112906099789815162133761613160420422150944659725474625076406001344035195852863749543548634281923284391399228590237465274699473341546249549817796127988038008868243813385322169479886747266970945003787340019350674830823243142704098451690653094221756393514656961780938618554061917054097122772456188832388762204)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [31365337175229632298092588354456450361466935828602526293145796017148573769,93912497812106992156067819211963833478001407735926,301056327482821820817913975,119639607239563778224646472363161139320,34536232493508411930745,422945495355588726481033357508620234472415756601255963896778242173,2080055731869835063316160683557780145879169,10385792160303081305601933384136834,1219719562930948034764309080835206035486855,29856974723799011426673701659523208,305893211515041628571711625,3464669120166117455193233162131575147361152794631670356889832094873738,5709682305021128614982271691762444252172269707,119639607180135402784030531391344326797,301056475002731206907934865,14604384796597057084334857435363479,980093644032487526311750642779923194263704,2773112635984218767575747279002,301056917940763957074213020,20528155833606477321825822455773341,15701080448951214103450950067731760753301960865,301056475002658631892744354,3783299521304600310704133355683,307100217990371321048610981,301056917670473209688504487,32174923050122514118827,304675872178458608581359788,299840168900026480161601711,17526121473371511968435389931468982,19148892559436278196873799185086649,257527765808051205059524796,1137464807519753185038748775524419546609149466954578109,2466258269999238391564252887230,163513705497222681088685605175672060096,276876482798848541182441665,249917580774117165003100735619352639683,301058836402145420894845124,10214901102877318076535602194049909878639179976,166168915966501174162496365469445273808,310731275904600404917893331,6302367029883692197439608841403197278242275026702408005844,281713513648315030308534485,153541249927301802122154667240429598934,2297896008576269410524477962456,217629966953473944232966363,122303580680447277030069407738269939939,122303580680447277030213542717555095780,3070196483124643542324197964005,310731571484851148498286822,980096302082731856776733579482757625460970,1246945478032187793364790638654289115494652,1361292982525105624788689995606390057089277,1176157437789950729546460656189249169275135,165507465984884341558303162402076244224,34536232440704204945665,130081674622357690499975845768729863248138885216518,15879110671674522766110326389760711172933564681,310731423965038532850399500,19311191453972049817268203862767885,286549216926648186575403278,769333374329236476096641055841519149777381683492731152,310731571556908742536214801,310731571052505584270719250,305893211514958047434389779,310731276336945969145461012,217632771273133028328225045,252695161906838642617891094,310730685608790046212241687,272039155612293426824493336,19960248367123705070286678087317785,310731276336945969145461018,156199705988202321730347541808031611163,2327604145468778777751693441308,249914985616113689284297324587409619229,310731276336945969145461022,37192905966481296636191,20852119730876065428007983645341984,20528066682575227219872208423368993,51628966284663177774645126183309804015715544463185902033615139,9244707590551110817305141810485015732691936653880566888740,305893211316799663830087973,299840168900000091882535206,51628966284663177774645128177476702542069510051597529341933863,11240817081016593323305066636449915657856104746,285340734711847585269070123,136260474646092411353457227679739296044,249913362567781037168032567747893049647,93912854624030168646038083783456195851785503422833,628659079673834998362312337291443398517419726474411439576505629053,538813640909253500768949353799905480010170359780129157,8028959808327175209988889853750596492920928648,137389182874357719357032002193838438548146451265934,165507547114522753803513355592439314831,1339513580597145970206311105336714051860880,3486193909219849949115162048914,32322118764118923655571,5709671412661667801437751461716731398862977431,3723869935610359491758892267928,538814371660044940970895017063851008153037185649457585,1047162328518384802207124217600531247332667051296294757133323896587793167501514157240756222463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 13612909410593640875384565813227349658798847563184693519062204898965894067889437435022146554550462374618792066908034555224980139551870607250152267107788933294537602191862771933271187405544991469537506887505829601774936115441826563707360372674515199678621418922855247679881900489977405255095127734477762557214187759609095070157918735038695068898241729633136127951526037617526336312985318296249792962800929070683979922273053910604308941724690906715309033387216797735048258871708376308430422100908434710815880171443555772438526296939404076944329035812823255904336537425871809487419577136824105407086240918037895667491407531311153552638901773500597509278717500720437433432706359189281946542291511112498015958589817808249209296077849041923015413857011754553851480433885064027150763012273580981029787020698228142057641675425470404644428408674260894615853440261251545533299950616383071616542024568612248026941139983152760874969428516480627887829741640961469724298569797309714830846911745496593355454620020152356862278549383534836094390793548803531798199405470793671021598241513719241891947553049907706657277983849567466122101566457175779513054252471184272071073981202186849876489741948294569749310397592748728989033956054346859145328845217328983394357718838106184429561179264465080006533047824262400583207388490617310782477898177685565364496190548595265781871333305640387108941939655907617094569429506731264191347809497463243521179383142753253410158058265546943743170358011528914000862327740896705407528823643934602507549459278457207267739942518970715541740218651047176401706429594963326585754009789509472585183254852594892305332428637164965553725189309281941560006515732163816544733317211913628978186191068653243432851893525951706167935598023624837468152618141167927180148720515396121836631905703528689183843448893156641614954116592110588526493413463732197165018454635377321453129410598528319385859836393612437304254314828125458837292149311987708713690922625240362378598392411326095708487772502352393103652655983298739461995361681884908972018654171248050671880328071828066424005756693826513583003325633766804265608989548355364097250101541580548152626728916916807300994855556862638992760508855200393020553322505906810506777380376256074865447316961120846839539227787354652886960016430536550674350411292037269098915074218270234070795042774836109642435166733865610248679941237652239143198475047896458319595450850917136252748118666298919866916469781665606314409930645089927341871041378043819963639107334558631879630423018034370504729213179689963993769015063464495494280048562015104674117871348668076114237299672620965363803324895116033125858629116547488798319681374844734682364449725911742593043221096594013114492492881150792003487969378211258961618232086713246659308044664289993974154939150808833748415390424098556346035909280929471167684271838500453752855846560558420468396193888501089473712246961864937206614483519079749657704212974030163121974450735621934983150077762817710863410408522179678161135749024955602518217723050025933751779554344783194256515082440840870369579599691767811695239991461465834529174248785343486963477230516577826017051620238349842248840528452902385045875575555105055427757119800776740472154091812498774946173810112110765064837495501444958816790983280712238860)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383391788115307452649980872475510178291381115423854811826147376787012137,980097632690179102093361419729104069409323,11240817055096566275859583434732400576023640624,165507709334172204166024616790575168049,1001910932934224081341218128303715752753714,165508034338052766886671770003363740212,287144239879220356423263423633149573692,1252391324725201037084668785638070961191487,3464669120166117446203171081662680391563736705432857342826880829405763,1938474340153106203218856338256224802454085,301056327392686045588666951,310720501114399977167796809,769311085983241370867451953464099006822934611433011966,1377626535569432921160978767821038704802563,310731275904600408675990276,162183666145628865615182701161516514053,91354959432904875553575790194477882066206176459649,769311086206259727842076042973928348716827679254297567,93910044675688644148424083931975125711760946641888,23193426245017241773386517943511664066037338019151904332395969954253260679476834778087,3464762923367455030390236757331342225740554465044002094176875005787135]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1468398483190493422850381612063969444273389951298262985853185175751348363280540261831013679874764981408708448296209937628235625047856186039525834224153604590514138456080921043852174072188543228589622794816237137901832584538747857548962009829560139043347984718047769556504761905357419128824367951185756610091178736200663548537832293846527188514093352415433062681574857383312390680546073821201635230558707698865601358905911534966082965789676335562527140229800244422746039425528808946465190560453735981418524696349346558222591779999327014256766374599615165107104811889443916120557310665769559511166706660685929407843475237937337280173485417726109065284196396522188895699752040869175857971042564025661294936252216400737116834581469992989189128135512458438349508143530904084046796069728502082261549718248796838791578226876705777988904856209276181009024282223836349500115601459172551627170518978101353126708446194868217663615804958330478652833857329069357606951438708995956649919690168842299196119932807474770047411318577404674758005824568336948225473916406111869384622177359399012570073699575800254822105606271318070654390919446293959934434583850400834355015890603437938372392409212512276002901001979166185216329040841456603395551168599969666397510204254167055572137870617623673257187044786912476247253313681759173594840383690938201868868391121363811305257885565485015401101979491802226853913231683636091541563839929194975018680690518098156645846404484839397369580196633846138311869232088828636105145107533910984189200971542618364704709644853066206002920383250242944990713702433974581531830155567231051909083967733352872004986215540440449257008427565304933143148728398886777826800774207616845588620058914193725795094913326452130295311539879097125433700657366448877432235392417726846649099321489948132333525766435600978088152198394578713962490169978514830812991800925172957384211653412227722640460069587054428008541232307915347450348058091364516317279092948037721437256783052885970395203240579019977596629884551805785375819997699793387685267279462912746407175789749889112480263275799730925998125792744383125168338197346093582922751229898235285528712088409759896751111121098026704211194380021936455030510915455117814754221315089026898138223697927656367818231067401428863544459897207233600561861352114079597422213516558966094382787681100952455441306580785376628938021547959997224833547673603840149425589792325538914280864638750526841667763361479643495185684588420088420125855023860908880097783119669758062965915779867133097290977845961879863703421919295448769657243109472740512097020558506448441472625231807419822799388583706379620676425295790192887412882064683300715532672489512223124893558076514616147959206070821087624431622250068939252060860316078891537590201235152162280183492742048492166542593827879518284252997340531188151167866887627295589364677452180733877930638311592)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463628500450273943899424308102432337861458981,1377621218008343341074624814837789305224230,10142403264407829938674408676047914,11463628500450273914078850082542593575629012011,93910044675688645365368754448322406870581674687532,769320586189909830696107199548530420986331333510741037,769322778442365827050890163168954991463152703278857262,93910044675688643904916420741630739839989266168879,422944893391352248077696684166775861006610430314470084260416896048,6302292212328104263517857327631022079951755475000109218865,422938063806584430561088640827963906166256288586988274822123797556,422933242256823860958619825245195387826964745500042606518446505013,93910044675688643904995554606897948455598233140278,769320586189909830696107199554575050084404479384271928,28382569432400834119299370656334040350547421485388962829318342332002516045,3070218249840036750417498553422,152879800381495481018748283233588886607,769328259073505817937320204816356391795036517882051668,93910892158452697951171916870379534054746223459414,51629088788523648864589086879948358005275237309235063191157847,36750039964923468758104,51628647429808975882472939837971177726219289971871553460026457,20203548089021658149998140960947290,461828407236815551720832091,1238070617589743128306196069468,2693894148418088044185012943965,1198462581552004827618424667230,249914985616113689284027003056651123808,1938368001264317167315775451431568929995874,1372143466029852895551361166880176002710627,236630168445999530354504638092465028196,37044431188388063362151,36454928011563774917736,36750364147119279455337,36454639781187623205994,310730389848395321295125611,310729209256774603883822188,230932431118505036459162733,310729209833235356187245678,310726848073533169061215343,310731276336945972903558258,288967363713921182607228019,310730685608790049970338932,20284846157406093961216479318391926,310731128312659809039596663,34093708813911246158969,1023689004011288154241705147976380436462714,156867484428270139825910440360955788411,526613085935828875141026877612863416983125696105264061294339603582,232510008790227633105300450401904287906931308009042937547867816304453434129535,93910044675688643904133945921703738624595779828864,769311085983241370864450156842759002376080384731102337,769311085983241370862665235469368235000579003270282370,769311085983241370867695639524848726030099362545056899,769311085983241370867695659336725057874642277629869188,11463628500450273914078850082542593576434318469,93910044675688643904450860989612381134642618481798,470665930986907869707757740271038003501709816894181825608770075783,93910044675688643904391439867726682881446386711688,628634368489743649754634966951362193004466863481150865891201563785,51627593042941651436733758635962843995502622195408934559202443,579269231770107468489985891473310421588556751856270989402036944012,42187652886250576425747409787343312401144073528184052875705030894607449229,526613085935828875141026877623497240989021522344839850826240933006,76737593809783160370438838073429894743783637495899120231955599,422933242207778008569767633900649670293209494431775469968609295504,526613085935828875141026877591595525661651797875964128004632525969,51627593042941651436733760629804837670458284763982888254225554,64283823966775985734988632523373121211392946482209801414556819,422933242207778008569723032426205941194294700749720490827230133396,51627593042941651436733760629804837672876431551117325956463768,3464669120166117446202440152367274619540094530330813913703116534725785,28382569432400834119296377498482977971901089094011348179338713369280298138,628634368489743649754634966951362192905431660928670297453505723547,3464669120166117446203536546144325482355860737735205779694858575592604,28382569432400834119299370655754112080375425770798176371996917457255971997,422933242207778008569767612125901257322799454609241268337167350942,628634368489743649754634966951362436393382107301195953258216995999,510158040362616814719476962540789320476192407688679791487452363936,64283823966775985734988632518505313193537751020040215046569121,232510008790227633105300444414862607339299980569216288099921048433823845235874,5823977114473027939297829893763191585670327280645782415989904962927780,3464769505385169366778562118222108176060959608816388526834246505905317,28382569432400834119290389728638924607166945227953254698473245302542220454,4745373546660720381869964422960248008908069883387245578106976332594343,510158040362616814719477147654396925466716531764466212376173722792,75530502050499799250380620422379320486777826203284848209837471,93910044675688644959720524898588590338132233076212,11463628500450273914135670629190262056595406325,11463628500450273914135670629190262056595406326,2638377051466531249259804993042118087626036869155630873073597088707315293974248959]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21315141069375108637393682166920230255348500057204509737918787711715983942779140306940596795910283476913241624013620409691557778595611362263907906727417453449597862873699413007966557935781712723359624276420210043934035689397800428114639940333960405372608411382763250255862298709062708255365230154379057355072527168757589184541508620795146431103515327591042126261879463163992574876228005364676977056024108110424574533820461188110182197867472347554910593400196058372802158797907034400811688525404410924529583145441627853935428970858967925750180450391494246825088559140817656248696738304655919969114060721028357341316227250185845182653267124696568923163272096757551161838391303298317610024211573755099012863546820436764352810924451224845459436966796151230453401251317633113235552274276947439483747173087654001823999791323970183207721721659902085025678738845132915603347455387233880390711405329818779692849297818040603547508437607333436614976426566582226972845936748753161117324071783581035500539062204948932068412918680898129922893157364143152367520816310595701055264739628594026896135444324938998456714528016147025822489431905502124509418472671823301950333640978058063253402785717825982927386619429092612988837084107755670240570943101658606643407607874187086991111130567107120299833905262091780338749873928870797107970799991585075970966560724558462256649135745437480393448789877001330408992943320107518226273621542074126053539615956391576592750021163484008366455969246522855651213346844133624217009978221600246605460535763206467175168232375347633871975972871145613223097676486620446065341712771269940241717434364978995067950584753674480711164531734644384281049469753119860054105599698781545542377522207037795168956153666716735561215572096006694668716029556241268626684596860733507637591744856664204743047750593099305395846989869006019826640497232658760322306831325816518596908213311540240787592644296910414419279780797352277310371763318867762426351774028150936973978075862272565187330527210981039647447131353680081676620100373385654109379284903056369139337535684931403708137461622126069064907504269636868248390365936238708332567738604659134774978115659354007327824458736904306762506309393961603547995459574647667928924626419892543215409630729790644460194231847643035315248827358825363843630661218542900625887152735713408288392901740533135949645160867037124018682570779304691069082236293537902007993479926916473809308833996312121599032304158078016535701911630238942425376423142441750037312764080473507174297657538455413143864935015225873927689451867994398568895013937285149139391962738346784189461029263089830659375394805923791845007730178268238094209512918282052421321323061195538690263784964451925022026513814287670674975792734055392125901433653690487215954064035672848893915088967702387513070436096932616115234516846953543937986040276646327671341355907469130655663255814611065780911610482899114524942256001543767668752126708842831356790149949187183302107439378902917669088409928879214318389890622110387585882904555507138168699735120637531468052640898904923766459686847622397756336366933297577016082147175905987613094422953882355358038651805786422685007965992442500532575024219163767228441052884330865481879874746927738781)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [91354825628434349714041193250821965510461877796468,15254224197877745934690625955184359,11463628500450273914146550961566793719167762275,93910044675688643904133939876189088734127628140391,20203716489975939263028115929710440,93912720819558977462269491367206581240031171493740,769311085983241370867614212740928662962227154000985979,6302196416374713310164780705955439902975549280905453289359,93910044675688643904767848594103380372934575964050,11463628500450273914135670629190262056595406739,769311085983241370865261453226905069193049272851808251,89161814843648758556849980846510409216432343891967]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12795958635918731822328544904776649844691389701152570127921092209369713717788296335923806939517611838304752915587729765789666552565816676447858269048597769125893680025647757700417804990512150637484901224616254631957472402864634982217654624581320819035195000802524873847088093407057640877260692980039845752717469486403756870927426118372642923978831920113356943421609670770849494004410632647796128751895056742513562997063395413132881821738033183310208949464858809946106301660646804822243677227218698263894741746507088247578327280435463580271236694887294592461180126521900896495582706331875851281398807979436193317123772924194354768335901916098509499852987340110880023407121398886480878640316702459973975753616022390593253340640297347142827436200796822427516139110163609612356086767530592281195137569551278957815502427881147783026316912700464573156397065541374549942485585163509933537085260709022741063207508624267474696108136142802339064817518107122964525533996852723054357531816553638534131183353708877357819378789975361838260852319598536676188352757143436558999617499968367363178988973122519149261585045328746682487904526749085654327819236113931683898142289483535416912318577102185068413597079356392651436471008167524618450359569355402233152943321389010844089332379914606890894880791725267145390905835935943146897416282503204168832522961749321303192957749032121215890738517126690119578792543146156987163033133860882244450769136942892454031107842597090378364742141076923326878352920530601085502572694308151146556195968591305431517151511979797019232402170619722359472507967883320344174271149397621339506121118648699098317249267608793970139166844728647779599503516415778145196521289771914365044623061748834870694319477478392482510105082125339378179698535993113209855049403358343470839693991580231318849588497385670992039456178753014880075184606599742769476401080217255504186006431291910109223793781281892362424094864424288423884367409223919078035984565473966586093095614825842917964627563681407204440815712170853987854779989565648163935009345124167869592143134080869471269948256845041553761662990922993046431772794616073436948681302204204290801514968401716440653584802182597837058761698137147802521806780337293782808172379040296188014935889381605028776917487652456413943251883087241169812519459513383536820257264169916225467829669106599270797128397557252544545692456323579534973588536302703018659560915634120487439438370780780512736080934145017989527819256463760821319901168280657730680387054867589978851410316808094537858764820979177291020878101515003893454982657945661845572512896878868541520045498932709213228801629360932597050373476451854607118394988121637896932163826422617430762527432982522921077934072533224639045107826709095426562035212687482187377115472623982035483801277243563044483307034784171667713795084347917199827014927066666257373729)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11463628500450273914078850082542604573429645345,11463628500450273914135670629190262056595406882,6302325125708746645778508085760627841609793586843689599028,1001910932934224081341218128323506962055252,3464721780731325663493995860704193033232688979697393834158142377607260,70273740852405831853696919276896102542086150683073383723289677140119530036336539041966395191771185297,422939670205160326150377208536728619834276213183857786184568586575,11463628504438120398504927740121131279765651844,93911471977827859747373562949131673702528487178633,769311085983241379510030946066764386843534013854826900,51628868204958062564426651077268197933806773274754451705348558,512279596206587842819966485967926089564656892536664593714073788341354644182114869628841153855533826922103159517004282,6752635608233306488203359134014000463503340202710245928709534055784388075663494056602251963976322850497675775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 610180355514629314439066457961312346383949537930653900873311562182938006871447178243282635241311938643056487297307531348987033933990674903309967995531015903178835548346120493604404361643258253064096900898845673858035092908473719557206298499819462202567516009007198726436665904826230751181565433304775050641167098442743969843994875033730667790514575617969900467443217160770248477649990787865887338211073302658038005356950450216275185403512357573191382349629529574540798602268579216878623799910394889047609672782594340684903132708522474143289628475785909847498289032926923710719784521651027279649618858342384434866887722561879508884145635888601004994273426643885434823411262411151998502866773258710918261051822716454228675121127995693861230757887547187378240093544462968697477519561699303324868727598097600698506710340678409790739114840833357928328977271532248959515220594376903673240146692712312950138801599903118875528333002868360541280190600106785674884050289408459209092139593935739871598761119648541469048874420779718815901076716321410527117764616991484008969896311248722616994540428025896371913275910033979016239824016300257436247591707554937149872275629079857090515931580066177634827397049688675376213150667156648429514290866687890172607217022970432142623755468505112071426448331367604936525210066093809724464567675217107394771157008226907054977434791887185254508021186016984149973900895895489947915338779771140766509194388856314331450988275202264937258358767661943702495447901929831665413845621389146430175262814124078145518415163663664793851812026566043908925113764767244630231129538207753792350474956310966950078293358250746426271189018242070014512991534677286524710328227131338310292683238645731070182199872417868188721946956416471126515652719898345981830594860413823888300995820439334829959569791461017425291371610054524872908179658455568834861702936943592189561538082110430306415352798630710913116290041271538009622949952180355510720731067025979174957190442810099443349776529529015103533047144832072523450665801982005062918060601170507730162926389049431001705677696517894406787536816087302671691413143096049003025963028868436850245046702740056561563414830973022538451065148222215829365600032051228773523107392724605836217087189415158729782629138421727803539889819025108087447499352355870362415211162486198301825435881998716346877655357637333434510483890636487752145413212802281090166675198862757597471873750028010562987903431185461433749969062771485557671032915900320248902415519068608810953138365848704666111080982642221667394998420563506085565756871720473171795892122481369624439173780850777486744343203833443356745780118068616850832777804764294222380910973338586114231859789700048789512886068614594884665824208721227563710060004000795000)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1399368713433871327402203379216625192321837]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 302 s25 16896 (Replay.Compact.unpack 302 16896 93756920069907994021111909191490205152046401479661719859448654460916263800559612719607571281973978956098219499664448432774620920571172928862346591146443366455002075405857629189364532620554919488877037073417749786239388122237678599129719673111551170878022602548357367046724043197748310209984951865869499364748921104244420922706572499791297498777899571498628960096747416557355159832116818266759090200338917087276240809880490132578914104257177597631612301248419556119297567541333168140757964802233209255637359283466847653837051223771873081775184354365962259747257163938456545712225027123956550369776248069569287642490375136004444845606666307141992583520092989601673677404522955355359439022103651320248600634081114481690121930909913332362317086037108175148380394334112528133681848103994752923507934811107533772775641687929778362744417627797479446150972610457570159291457823004219087950343008330850763202854198561233256235624246023233296637054046739449134505924550985484220038295522879003752558297608280848615675605078654116231094960187437358008722824251446296942724447849342684510142856583206560708688875442285660282833609691965607621700431840079598250103939980154943296455095367252223130008653733593565206921546050801271739709144143150218851718509077889730699478784659348084454157313505455668398825489168643663981339657323927293031365837073360869063877552262771307449146130748039845048137684571846040794150983580720868223460770347712089855014197289456771253336792868291124607211838897216825522412133816448036504621022111363329050695080806005291004641542084999730406817327761592485865)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343017571067852954271744 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17197
  rw [show get s26 17197 = 231584178474632390853426734230558169767000731922012276343017571067852954271744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343017571067852954271744 : Nat).testBit i → i=29 ∨ i=40 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343017571067852954271744 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343017571067852954271744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343017571067852954271744 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
