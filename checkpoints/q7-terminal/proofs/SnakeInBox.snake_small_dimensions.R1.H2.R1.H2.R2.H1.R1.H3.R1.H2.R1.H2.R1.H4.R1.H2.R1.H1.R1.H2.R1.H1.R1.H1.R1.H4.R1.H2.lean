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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697043081) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 15944596496403)) (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (.fork (leaf 47830433718291) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48930482233367) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))) (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326811) (leaf 88521357582479)) (.fork (leaf 105014166282391) (leaf 122606352326799)))) (.fork (.fork (.fork (leaf 122608365609119) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 122606218043535)) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53328528777233))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671490523280)) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 28040029822979) (leaf 54428308889603)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 56628540137507) (leaf 56628540203047))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 97318121824421))) (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 128104984289445)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 6862972516324592599178)))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 59926672416811) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 95119232770189) (leaf 103915460059277))) (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 8707709976289488486564)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 105015240155307))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 131404458762415) (leaf 131403519221903))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 131404458746023))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605713)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225878437907) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 6863008549520194945170) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023577))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433594008)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 139100906021037) (leaf 7084401006900703232156)) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588483047582) (leaf 35737953509409)))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 48933703852103))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 59928820162635)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192721))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906933904) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 135804250415303))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493337)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 141302345490641)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 8302034753247350751392) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129454063665) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419314385))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719069)) (.fork (leaf 141304224653533) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985951) (leaf 141304358985919)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304358904033) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 141303956250849)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3260681) (leaf 3326217))) (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3391773)) (.fork (leaf 3359007) (.fork (leaf 3178789) (leaf 3211559)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3326247) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3506479))) (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3457357)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424599)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))))) (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3424613))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3391851) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1138823)) (.fork (leaf 10201653272) (leaf 11275395112))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12214255623)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 16107233392)) (.fork (leaf 16644104312) (leaf 16912539772))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (.fork (leaf 1138767) (leaf 15033524320)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664323600) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) (.fork (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677589550)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080242740) (leaf 13893009460)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 3 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 3 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 3 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 26 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,46182978195470,81367350284303,81369497767952,151738241945617,151742536912914,327691245096979,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,59379802542110,340888606314527,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,85771840229413,94567933251622,112160119296039,217713235562536,94568470122537,367281180872746,376077273894955,393669459939372,499222576205869,27651248174,62015180848,53959954481,62015639602,57718050867,62013018164,195732667797558,195734815412279,230921334984760,230917037920313,459649822396474,512428528144445,459649820430398,512426378563647,398961164933269543421546561,58794086466,63089053763,55033827396,63089512517,63086891078,34536232497912903700552,239715280654409,178141553659978,239718501879883,459650896138316,486040249208909,521224621297742,459650894303311,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,21745864790,25503961176,29798928474,21206896732,32174977212080062009437,208931102888030,195736424386655,208930563919968,477245766996065,543217001664610,490439904563299,208932176760932,204533591281765,208931637792870,490441517404263,486042933760104,486042931925097,490440978436202,481642737930347,552013629591660,244119770468461,230925091967086,244119231500399,512434434576496,525629111111793,512434432610418,525628574109811,508035312357492,543222907768949,525628572143734,543220758188151,244120844341368,239722258862201,244120305373306,525630184984699,521231599505532,525629647851645,525629646016638,516831405510783,31947657344,33021399169,31410196610,31409672323,31408623748,33021464709,31947067526,31946543239,31945494664,33019236489,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,274909317206173,274909316681886,257312835670175,556419732115616,547622564827297,547622564303010,556418657849507,556418657325220,538822176313509,279308438048934,266113761120423,266113760596136,266113759547561,279307900653738,279307900129451,279307899080876,261711418069165,261707123101870,560817778692271,547623101763760,547623101239473,560817241297074,560817240772787,279309511921844,274910928015541,274910927491254,274910926442679,279308974526648,279308974002361,279308972953786,270508584964283,270504289996988,560818852565181,556420268658878,556420268134591,556420267086016,560818315169985,560818314645698,560818313597123,552017925607620,552013630640325,30507002302834934255472677865918664,379611858025047785011482826,25962752060549764298613802255945932,25962752060549764190503218990452942,3723878398533908715133967536336,290175846595386507745562834,33945864616760112255189,35421892403824187412696,220051064661213823012311257,374793864665728548109258973,295012731564574974149791967,25962752021863400147132925538177248,25962752079892577304352679485509859,30506011840789485172599468301488356,25962752021863695240977312612389093,311907879299243541086212327,23909610725211147210984,2416152810,4026765548,6174249197,10469216494,36780085488,38390698226,40538181876,44833149174,3490025720,4026896634,11543089404,37853958398,38390829312,41612054786,45907022084,129757137703173,129756062912774,411265404080391,411265403556104,391704363136410020340699401,33650680691584670011658,31289353326164871090443,33650536567599693697292,33650680682787769553165,394124871286943072905269518,33945864629959086248207,186939257491728,472847183614225,481643276636434,468448598135059,481643813507348,472846644646165,481642737668374,222127925072151,508035851194648,516831944216857,503637265715482,516832481087771,508035312226588,25962752060549764190503219527389470,2525699939344351588937154498847,25962752060549764262585005237047585,25962752079897299832976133247766819,2357267556681259372349974155556,2525699946428766109927489311015,110874169640,86178107689,37635807919851809476907,379619974628471217820340525,2079954478262363281442927644974,3109892780192054758674024436015,111947911473,102821105970,110876397875,1399406601705811616492400286812954677154104,20203726429766389912307142815322430,461828554846805744978694465,473913975381508598435877186,494455678061052546466844996,2297839181240535331792960917830,3723878398829110705291095970119,22068380863841420033864592079065416,2367220645020199975997378335049,295012731600610359648588107,2060145022143449308805405741388,2139382855178826834701491671373,116243075409,3733781910583041524623104545107,301056917940763964056211797,2416744296976998214624686018903,2060145021258005580073207730520,5709682305685905030576451060872606052309700953,291385511383846930658562395,36750364204313750999389,461828554846805749273661791,295010370147117758516138337,278084965896596592349352291,20203726420095426365493659035701607,102823137641,116242747755,102286266732,113023684973,102284235118,110874038639,101210362224,112486945137,102284431730,3773395991840173693419877044595,696981374102783336584288512231770890441076,113021522293,2466273990020326973536880857463,110337495416,696979375635865440794415236090395668844922,83086161844304760700203810415336296829,478750269027835068952154494,3723878398533872666537954611583,3819501137640591745,3070237586602510439716137668994,696981373615926277934134157719443315626372,2198811231504886504404969623942,3783299521305122794240196153735,20203548093857361500525246817014156,2466236504464184582819367489934,470287788290532664729211280,470277161668759962972721554,67797605706495997883648211980384342422,301058836672367999631790487,3119739471842978618173023195546,3070244840157428127491185906075,680645826161727554313344698854611398824350,85080896402656397139494066357909393826,302266581756288517379789219,105505788324,3723877189608053071708579172774,461828407236833154376339881,10304702164991478401066422056653228,111948763565,301056475002715806500065711,10304702166201142054406405964435891,37192671763905632932277,111950074294,3793203041324257920268678074808,25151356591633120091278263918105018,3783299521305122734857978089915,4060590826956706340654743359932,284130628156466261864092093,25151445801896717317554086385226174,3525797111177821447951515521471,3723878399419406515654096589248,2357267556681259363553881133505,1881880445346907620353327534530,46773449806549502104435078530350984275945695023559,1733320387077744279796490441161,34536232493505190302155,297430878405763610013012428,3169281252668854067275066937805,1733320387077744297390018793934,696981374102783336584288512231770889916880,696981373615767788967665741560503438676435,302266581756288516842918356,37192960000856571285975,37488324078818037895644,37193104116044647141857,25475914766626949163754738743677411,25151356598886822673028004585443812,3070237586602492414317411733990,30830530399284500837764638853992935,308312391481982579375968744,86177976809,301058836456188620449812971,3773395991840173693417729036780,70456386216624323759461067773664432624,111946928625,115170382322,461828554846790351815905780,3367340786149004507199608328693,3783298311641415349487571767798,30830520495764186554687255288386040,479948568225676996370371066,4288379048182891887777912721915,101210690044,479958604479581744309408254,88862855679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 42382214907514409322897889132754467333399195436844473833107897096790695210780524938012357168770751283450464867527997697508112110458791046310218710167122043276143304495950735526236912179270454555811743180873375926889194047429230146487842737143294737504270945669462301196792322113500475793123334783589763927858256811908298613360683565134296805465865772591954556091215541665902231536110192627481607094388666121690121752843929987569957282696358466830889631722204653042830668408716037515840067357208730253823985970383375457470986254484135651849365771468746529870608641234600030215388731866992722104860401807270871904314553858923496084056995637923953397581735654549730232769022580228184496909331892753714057936670056849065219632778417227473906031920078762039081226853786299274161994807710960820459057278519222197303084374711502921106879247063596311645174245039554106391074321660834215580950279208172411369733574647182185370174878247079103442592157553040993857513438694293153025186359976002997655282508549497627536097655670734587730843046899479024968892181857229496432300528317682443412441256819152448683865433779727413399321405020654288190806092117620055955913069293554220481117759448899419320714800888405931052317026915938705323971498448924168016880333357334443004335878283301572041651942390688886782082647770859466905292661402507014922502958897970284993938578771155462004804966211729907104221430496474866451596953268853817794727080261151274249361776030741691055691007457623809503046164687146077684687143636858369861994875916088665226498513515419156048201588676798999235196222257977892553318991492079277969621437216748871642490953019119809025128444098825113126978282420746333920255790177991436411052083009464376383687201345220606625524660794956698258466616458424526423092622793940471074650021172088548461523141416679634962149489100866069959455396734277343401526082723397686502486413386306317226033439856417685355979049016084706226439521577095325048461688776122208987295841248044591547728715073473951847980712204474320622366913603747736934193936069531071905860886880390195472731359835505380744322930274540702194505266532829002393926535918569449028142285427132265716614693302932919930286870173509689522138634048395838058144310374012491244745762263694101852777229827493183030118529227774139828245726820422838967451323286294358077697386758113693803896615797355735629874397090296487143149954664114685048725531188462361547392760990005730137037830767471976972345062301681056125496231507658441768951020185867742621003528482150989930203008470018534339190831727265392280001453166492105442818160350174173007698408709940039700701832966571525147282861705619065892741525517109456686325016576507022667715658219401080925515492329787730594849510815082329491427349733228326220885877884753896339732364217853779834914367842236057523737540865906824354631648223756650024231044064553066558578711566917176038765915741477728320723134385006214495553727112000880173755111039565096252055676623199284834127913090584626104087678926235278432042253870686742285361140241752088291353301105224862125784645737800260213257109574399492688490012198818034954754684934477754661094325887825718657964217984277553215789779509156271311551021179918632339837824022330410234379760315284693039449769262608482370769444237256545846845186435835027177464510053421627504163333122946907311219500369834124508248607344688150803630374281782902224542453813729759900785890383921260346600125985908062287225817527804457912672022635902901718009846529152403326429694828211605399559872498369477377636105656306443595072933318274340422362819179700589810996711456560213553806007835596688439386058762302494562802631239900706178330714045738597006299161395957480315564114783279891488220844440228172808423895703578419676102618867287577312809706298423145237131279109409493922976506008482345443081976283889011536088924404799156636468254127506085355005840971360097594042943902780729033255946235477565925955865906789839901952012619071752874221779213656050163769496334717031238836638354513775397127563139148687654845191400928221090494574531133170072782453399404262931289213975293723569903264443181626228161826715851044666648147757367102695570089976396764389585918851254675254621167132607255233856417421482040159324283608713756701652657657376762538326880790106346740585146652666140491777244526929361502210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70457359891139638563532955323616924161,110873776642,268405146651481279625531907,268405146651463656569278980,696982703006230821012279327862065770959367,3733781919438559667073520112137,25475914766627096899847914417197578,696982703574227489305465605738508566008331,461828407164757958756635152,301058836672297609680687633,3783299521304960605267365433875,114097164820,37635771961429442105878,3723877189608053071699988222495,287750321236822341767762464,116242879011,29856974740725743914825768682164773,3763492480676610742045980365350,28558900509164714133691705498047018,3783299521305122776637540635181,3783299521305122741453168022062,4090301387899555467252322341424,25475914764209097614608468057952818,85080734083956028483959120700346536502,25962752060549764298615999131324983,16876708018982908520069503486530104,253892933046530587658666959617190629945,102821302842,696979375635865440794415236090395400507964,301058541308290038167605823,3763492480381408725488492253760,3109780340941191465814249509452,25962752021863695313034906650448461,3763492480381300654490599133774,3763492480381300654491941311055,30506011840789780536712618435154512,25962752096817538850997489246409298,111947453011,3179160593728676871368181158485,3763492480381408776077034000982,374776154674522877107835480,67798417171261757632956485501488140893,127895220370994013727906730510039206600894300590688,2476177510334501825987165655649,3723878398533818651929728488036,114094019173,4080405121582948001594859852390,113020539495,110873252456,109799772778,2080014525801965717620751525415156205392492,461828554846790343225610861,3793203032468739777816115024494,30506011840789780320504639868670575,98524959349,25151356598887265412911167240442486,30506011840787714231125196656087671,3080149569840360739476367479416,25962752021863695313052503131984505,3070273863969513885511768937083,305895129976429694563029629,3819512132756869758,34831632655246777520768,2416744296976998214634350711426,374784861591768861665694340,454574557099129818909020807,3624823851101936661010415194760,297428516934256594264887946,696981374102783355927101626065837685215886,83086648750900355681845256572353122960,374784271350003903954096786,301057360662648111433388691,489630011036498777707057814,3723878399124258614864468775579,3783299521305122770042350178972,70456386216624325530816945786311742112,32470161148251430589090,454574999821002989960434341,379620269776376397172642470,37192743713720954688173,26043881735241000870702729293337268,85080896283817780883480220993607144117,304674690433802035743036087,4576057476125528763,696981373615926245292694270235690526577340,83086161844304760257265753474571834047,168831428945062808904354609130473394884,4540129834176254662,23909772878986988360391,32321614270791040504521,24339961183164980600127593654915786,696970071039894946381681397786508253991627,696982703574187872805471228394173193687756,25962752079892577412450068075025101,3109852876342722328979213030095,37191554706249824998097,34240472037204135482067,102822351573,3763492480676610709047746138838,470287197922664710911759064,459410703171527897864082138,25962752021863695313052498836493019,85080896402675740690495679971961869021,374785156793719442012574431,2466254643221779512487256396512,2515784337298990773604500247266,2377115705658083171548561806051,2377097571032919189162559148772,2377133843235266637691430245093,301058983453607876630287078,308312538371295651678524135,278084522940494462989243112,2377115705658155273132728521449,2387030109256473998780303807210,2466258271770738336373847757547,2515764992124405432542358541036,165508926833421732786123997645828133613,2278072040624450910164612682478,2466254643222374047011697201904,3763492480381408751883483222770,30108185147923100734196,32173968282603196322549,32174472685761461818102,34535655966782998516471,33945288098829181195000,27451890065298370401018,34535655962384952005371,29517529023204852634364,29517817253581004346109,25385530408289024742142,30107896891158669955839,33945288085635041661696,360275537912893099765469953,442483380261475680100225794,336094069753274360757031683,319167042423477278177628932,319167042423459685991584517,355439244338615427194229510,423142632912737698656752391,423142632894712303955415816,423138205676134613663027977,20203726411630140840278752526734091,285340291935918021595534092,1257898213499540007081870234381,3070244848864345375677988147982,1257898213499503969488221246223,3763491271455481050856539722512,3723878398533872686328894493457,3783298311641415378067088446226,3109856503562975099229216084755,30911660032861337989466484223644436,493256788495342665231176469,493257378863210619048629014,4209126711137056274081923863320,4209143638755366494641562391322,4129915476241102157048018440988,113023030045,4169524719433412293938318611231,116242486048,105504936737,475112864947218479671546659,475123491568991181428036389,106578023206,106578547495,107651306280,107651502889,107652289322,107654648619,484794307758040261008233261,108727866158,109799248687,109798789936,109798986545,282920816586820938068792114,282920816586820935921308467,282920816586820932163212084,282920816586820940216275765,282920816586820934310695734,282920816586820934847566647,282920816586820942363759416,282920816586820910418465593,282920816586820932700083002,282920816586820917667697467,2317687329479273208432643674940,2317687329479237166440948110141,2317687329479237100470249460542,34536232493508411921215,2317694585100622549241644585792,2377127796244516948732844577601,2456355958758781286328536011586,2317687329479237118062435767107,30255578934535570723652,34682797512225863111493,4863988760683451208,4863988756925354827,26566446318966466548558,26566158057803989259089,26566446288180140970836,301056326636048318546350934,423138205676125801732084567,170826001184781784651494540172781556570,1267804147680352996499180032860,1198451700629332496592531133280,35420883269812655395683,424348016777308802272924516,37487062721259959587686,897986070980790432665326748704344868022670013302510443,424348016056649290152481645,24795342688717003559794,166173459780896683451945461498086232947,291385954105665107338072948,443690829170483356947780470,278084522940494471847613303,3723878398533530386369204687736,3179184781247963065413590029178,3070237586602510439716138193787,249922448552422044946299815446302200700,26861197825993812513662,35569448322215824233344,11374741344232656209194801026619450052029584258,3070237586602564485112032072579,285340734711818994744169348,2060145022143449308805405610885,2476148492572930182314990343046,2525695107773648276458404778887,34240472021809630516106,26043881732822558899625518589285259,20447046011897116604632826269275021,34240327906621554660239,3763492480381300689674971222928,270825064199759061132022674,2228560484715800079741590737811,85080734133505068915752721102109676438,37192960029468036305816,167502525477800362327216208234809529243,696981374102832883205835612903788915725215,32174472685761461916578,99064255395,3070244848421623515705372251045,2416739461273719753907621893032,696978715322273227600782983254887592301482,27156778182317086839724,287752387290192760381084589,5709682305021128525822782831440113041165554609,156867889997223168094216690581917799347,1049896470536797712518548263863,2476164203885642158507327034296,25962752089563983969364895201006521,30587141450182345155273775549158330,162184639830051325739460439622682809275,308313128739163604153668541,169496610900009478621783704601726948286,308312391481982578569745343,383169562539996314090547665756871221550233069853807577,10385831803404903968651367227888613,13827670812407430321789372811158974516642255846,252563705030938630862968020451947221991,32764300128355721909225,3070273862641348312204681221098,308303831273901288814613483,34978161647371867460588,2416739461273719729718365950957,1388516236492808264988463652206658511836144,2238410805652363463629657445361,696981373615767788967370575634328238167026,290175256011325970941252596,166173297343346817027320409715485774837,696981374102783355927101626065837685740534,308312391481967185406956535,2228558066273847025726294823928,2545509405499051036976123712506,304675870953345364148524027,30845766654107052020732,25475944474770040463735065636934653,443691420259010822885676030,2387020430027524740010880537599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21093267769048854459757884301690690450900613166987208658650783479169554564926278887370635139412160912976855418562196092477689730365995644816108395793756920670933037559406927138648586028258082650042676875301121903833642471450862032211423963861066485831114926889781134074778524285209731153205767421489757741780442283374484731126925689136558168477722298746803907188134518517892957873247792149316354516096142843940294283872875100346471616355925432121786794919883302771331921946339022689063740597022930433461794256437431014489384740296675994377929168388242738461447469849977038745873138985556194454162897820062007748665799957016897786120400733854750257385402655562449641230807474218254152626951554555938398621478174665244317147640901724361133946280383155153592164156168574295798914429639236034951616112278533561520051383441957541514610435072907380784487708987968004559879821939059842327187194926908563859125706740257878192148820384470361057771030938696053866296755939716268895022376018435717034247331142701093273779658019186470767251084681594336215720105482795372444235911538435070055563261711732079142367196663731363944320658302955478073122618367375162119404335076597756852496502856217330098080378562473806269715133839847110758232193443738667090013004547837003758895797499619237202235265301429346722377018155351636214020988794476127793344202257613280271107423311515367744793528643416196919066588666756333306214437113278804168870531221668843211779826148164459344245658579701464793407673195904995880208743850065552702107084616247747333783139644403934532273074520635512699548893221944596033415506437734029450265467609509317379707894306316774946639767155613340519264557913805268491331513958394900057392113122717434986357905270675185472005972256634263496882241286647782550240266689295877247045739729191375333338161010692076872464941455930652470023774528188908825712255254489856724057408312967884742383145261776180151618158251096292142347315221399333143708046020051076725601015920611687592445110111207937101813677892068724310347161839950425743536156167384511813101620387025650527517471017964588252683451174124915570588107265754408180054080327583926817520877114683655474717280380298961283664351992174330819532805859649419455429510850062908502504198062075573742456787607463219681196240112857138437019116557987047008891929071528766532660658307758838463381676280174446115582025156735025677248803273115338131321266721738470612166956248936835393169918065952540394488696645912631325717381106789534159804644839181820398912529079564043534008096938079228583855377343244644196448238701853073002835836476795190210126311639571593921905164003679554577171606333837483217661596334267125561492782197139634121868295152243877908429205018192261268225793746323812440759639133159853432693278323099051273556544659842110837459416758535717836909237116981949728092203017876645897976095843196068917211379584736292635013266015837515910816883199115481504931450399310250241632930510718965909401858725656148802184273990350377922646325666195126296812407028507110389892124753959578718375603032372216175233126687187974343842596589612797829073475800756695233768480880064503167967371005955430537486441625507566597782150825635370999496514159619409099037935495297968940763121552223229237024492277663144064100650292747468177941419918956046397271121053707539294165647803700280974157137987486249532266981432991298506692238854259905959566625090364168894457817537678265129245133527238682931893631466058543909576570839518039228695608121688956431204401749603175743806268652892808402407055301626918891780999307987067821495963211631944261825279458668979690789074950428074407334366660742792764948520966142059590621647181622021009459597375253650267563218621562856204292470550436687785650341917995103339275784739918284118778860169913199851749816485712377431963393658518443770127336529356027740661784016414458439225413916983218524487205133854969794267080667094441306722215897449277130190006543715439250569929431714385874463922043602378377833987475390725)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27599572119661793907723,285334240448990937893737485,32616654085183168975886,3109858921414632362678089487376,2337514919485481402737951380497,4040787420632753455921579234323,2307797108824709400086336640023,4107742508908418072,275661947511497510402855962,158193547912549007825072134718018425887,37045314008291889779745,18661936406338383646187279353517091,297430878405763593101480996,295012731672674566862410789,297428516934256610371114030,15173025213057470253266557074019399,36455018197933184128073,34831632655242214118475,2159214076980476694651882574927,35126023839124121130067,32764840562511371801688,297428959638095568348845147,2357267556533577324573147829341,25962752079892577376412466640622687,20690504250582622850997325603148896,1372184672503469469728330842999769879417968,628608254103506612568437919512816461300472569293975172124856489077,25151356650877569018342764038394998,3109856503562993133419739550839,193451598171349688572155001,3783299521305176813237878625402,28042438110221288936572,3549179592655148158,27156489905753658496129,227305653569584767202825349,25962752021863400093072132722431110,272040040677724198036313223,290166990302589735440487560,35420847241015636497546,2347411190672137388032001709195,290167582453918325531743372,25714074064434744971474952225306577451899612429104711260411026,17363723542421162508475751477154963,2357324384901662488107598419092,14929656121781454110424799922885783,4209150892753006033583738459288,1285060426603059688532028858361087620945049,295009779833293012843762842,11151407181958173927533208355902877496682091675,3763492480381156550297638573212,67797605706495997293460516603259196574,2812787161613437932002821411999,166172729079313701009882182610144007328,2297859734160186512993977930913,461828554846816746537981091,2693894148418124077380078539946,301058541308287839143498924,2515764992124459475737886987437,26566230119793120908465,3892234614885201898028365321396,461828407020607583086941365,388084079850297963568534713,2278081712621303637556715984060,2466267943767591063765951059134,17525824341162468728607610947966145,261155133526676654541411523,20203587747833760903694381546607812,3783433726238289540885537297607,23909772878988867474632,1383073708244919693518825412260563230987468,3723877189608053051911195858126,20284568800803837126079475362960593,85080895838114635599865756829499790547,33059303711606328693973,25962752096817538851015077942564055,301058836456188616423281880,84415795567505076860223833260879025370,3763491271455481086042254513375,2466267935355065087440246281441,3119763660248158914107237438690,229723357652873638582654185,2515764992124333300174819038442,25962752060549764298615998326019308,395860426495215,1782829525430318214067821090033,3763492480381156539303864472818,2060145022143431281212756727027,305895130138592277502956789,1355848464654430051047490965408737945851126,1355848464654430051046900471439995635897591,1339509593156626763700139559857064060261631,1881880445199243593572080456960,19554233678300153756698561294374145,301058097577487400984384771,116986019511631773278714811225905173765,297428369414349415783273735,28558890586300848794977315641627912,2297892374567020304221400700171,155537363828188414190911622001773384973,2476149696628070683185024570640,305892768721132862574302482,25962742176372263129407868882031896,388084079850313365321618714,272040631477986096472167711,37488107906035924112676,2466258269556516533790123365670,165508034338011656914704167574158578986,302267762492004611255801131,217632180797026935816590637,256318840042486368486102318,718433657341229006252392696941217258831015038464693552,85080490189924980418096507144166085937,13827159004460654736820486876101890863656539443,213351479155266679680882796648219743546,25962752094399687139728229582411067,3070166259093691409269766526268,374785747035484401603122493,30994037658708343454258576972453185,74445774203715786664649797383481398597,3723878398533872664338930373960,3070196483124643542324197758282,2515783121436420671368144131403,19554610058014967366795932783482188,1238086335248711590374569448781,1355848464654271575379649322934668434740569,1328614575402279006252855588328451545371994,478752777568851908727477596,34388009943404070901085,3169263123504034417097611056480,33060384707474399073634,165506411566984836450477357222663427431,37340732067863076672872,2337443590648406740183667610985,2268149173217337386396398392684,243021246520722781740602734,3109856503120181183866148918639,25475914801685945668672159140975984,253908023169185270478725872963636598130,10142324010852117916111627854058871,3723878398533818590357076350329,36602663981589582615933,25962752021863400093087526690985342,15416473566350498960768513977292163,32616690140372225660293,37192960029470452225415,30698553024673011176841,290177470125147744106059146,304682366351142062699189644,37488323869908681135501,37488324131594596029840,307093723817705459116807570,51652612997558112589203,37635645810052944598420,35421856282648058959253,37340443892473248224662,2545486433547042891815368398232,36750039923142027220380,1782829524102062568768185963933,442483380261466868974720414,459410703171512495842432415,302264220284781502705276320,379621155166037737070302625,272040041236183747312162210,459410555597559907776632227,308311652477198167364375974,291384329711228145885451689,264782796915679820830971306,454574999820965605759784363,305891440501511969968035244,3109852876490368361153159927213,2486073775323033812326495163822,156867484299484476465528875971943994799,3367343204443599790203704841648,2971186667866548685143282324913,1109328479248702872074074789298,165508034338067274143522561617041167795,1267792054142494204109090362806,10304553583165017636569135665092023,8600633083084024112648552952436152,10142403270453049909069244167624121,1312287004208619690570959104773857100633530,9087618921352024811390322480584123,85080896363065285472934564519535351228,85080896432395979681468193672747455933,85080409565416877166995646704291878334,166172810535768285987940306368754324927,84416120135610193864954839932163855808,85080734143412215417198796830121137601,253907698650631607918955630976775787970,70456386216586847059251190246918002115,85080733846238899944036504130804291020,83085512351595613066579389929799947725,90989450175546810246625740671404908026096034387406,15612209517943605191394862202922440310777484751,109617440305272269612466644128948348147298585482704,46773628239745643809881306854939173011306607482321,307103759765233473282512338,305890702577699229794440659,305892915610443749014705620,20203577843105996864890802501653977,211586961295173613380834778,276871612173775768615228892,2297839181240535281210862245341,152215024054979786133231302857736197600,92815345891392464109853992568869066560643882685924,2436534410725430145565474985445,2228535090779325331316591236583,165508683404873060615665864757854475752,2387033736476961006795447834089,90988870247249385587947681484948158317568133305835,305886274782577214113617388,15173025228775276867791585988449774,76006114362384042245938581470389719082221996479986,2060180080992452322434877003252,2228539926335264039821157897717,3179184782133857213492353766902,691534862065506381993547226121776928298488,281713808976379604833342970,299840464750361257841006076,217629228957768535959148029,568765292498023771894654980587138489200973269549323775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1289570432824073803952903465917388098315596752295234223823184642836521800190452584107809109749090220769507931929189795736664889311735898520038719633972078977684755055744354668881282803623657720754773666602207641110965737259241928004015114873708510203870217695605916526315552787974211702562991769864568897892329030545232500830845724311191292904466153750079190070754333114326024416202633836189459545974079129377576810811796616663491349186795141567122071376516140508680491197205778653273378542231292896956677862445958451110712744880618832859442346475101965598045838489372383754926769693426954545437558493987513341750879344097822491022334507798680641666408199000675126978615653675525515522039132322787784329157976425814948468101373894022685670471199795883476165311985734687731891382121931491793116793901502336593956024859507344049643073964111086197772396261020316518981378684496549700691361665946058000914136975866151942489287147046203317874792460987889489870453295258102455264216094423303251028715168572899475091124571955416239522691174894095655517586626959455706490755687596879460815538718622867546875032778427744848776599435719140902329519661102277635947201777151290242528965026732363240247670334171620673048616862790865091426862422789363313829938165413775083483914123932812289151458121140060496306516912631198814488258055694655241942255886399065858905220379660629608652952796669581418217303830126703789071060161233179061618346239699637671503723907477326439737705846740056309454083896203562873398335314041154814580537792216903242299734120572023659098317773138486900294598385714839714702742150484093062679577081119453259666786687488369664953997543508716987371794526033100613722259921478144727802488227434689548919651729932011720751586430928629220521785927128761482730436414334978595172742780698105957407564555311847124935473611270163352692424396647185950295559742779363570189283725796257831753901275053774194806156467187470832266061690219046796983351893230946642137809219754690369211595886767186497662788327563700575250697925649396054060770280087126208924673790261927312519420829449573513725726584159654806369027087637567852632012326069528680115744683448455024119454966449128360319051058840532834537789458574141392816346036297894225737123278120704570168335362695004009741223787872009742482438063373225579198288048202344656228036547651146071994008153414347491643161977774432817049570754562211361102834976078242425973258679241652527976645820220634152528497440955095579188065122159741440561082125334757662975658318922117672094629718771222654427873503394180651474204634954962329266389408593553493994795463586213063294547099650733472068335129482337471784527238702853540315767637901370742892749940488824420488425030172165935514648799546013821391820750784434284672269462518670745969619622895068856394025372648861233449601281992571028652720837737301422491748873586765222796909411088458981937314814784734626147667146370367062854513521485638250501981467434501308020805526140879297763798758244508332485599430142428110925613029105802767015239656408542380373909383335562966819299738477315807878196967211168979543573968271605056350544049954951113575294484955747786687033792153941984922413208621439163562070055494929413045234777970969595078205811537315472765404650825467983118122519020443410877971032030425561567945558062774019391804476324443042185412826630439180347196585756486258226412848152270408299739959322892753505655810594156754650329608604325985499313922579799972204075700601968641892096308171654671787982255194370809037833873662425528100366347857392921466741454173636512047469818961642987737236867341076362126506350562054376052939867990584529113637399733693746787201264566100373418147195086724665983267986546061599286930042943512940559539952348291483273946428131079340298949840869143233355989423385119917821463774150416810693232676656247436584700492558009368822)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [217632031421548735164454418,1743228743095197694121862141460,119643664196910312751389267115007153695,38169339796712547839398329046806206411855770459511655730124320,37488324114002409985577,9902565446186700534591874487618381751128823348,69429669232051677124416843215869969044058628822585,284121477454383237738665531,37488252056408372057660,149553565939947053027451314055200642642,147557452118304319804140125548139714131,10036424362557646398035987944799701197735466589,1355827192138204139176572763836292007597662,297428959638095568348943981,2268180609716298314190660703856,137753666422673856860522377429902136530600011208315,696982698705854903083654755735878830331518,26861702092809146308223,144903377384701614801874621962836514432,3070244840157428127491186431620,1355834502567622787265263930145138363995793,754341655373611264110231292403547115529818690779027094,4316031303732320324158857435616023886352878099536690026141,150907894869622587603185731867889738111368883312288,165507141426710554736156351393744819889,3109858921414632362679431141052,1125518863418328187882440287194881887386046749958477521,82217585551246421904972088260990534663740534298347,3783299521305050712448312383212,10259567954076958505627575882052614690029836031,422939870827210583848749721552345097075588838131999039883360081749,82219369643531405502515309589948464773780349786000,232515089055246845942060976384814188038618925616187459606922591798507869050792,15603823489356448720255667809904459441843882065667091825948935315456211363994996053960,272038565226472660842092489,15603823489352031575625546654806977711345312622718797976818061589815295853825889146837,2052710193308025770828450619373379741652954,2047298245255517294055790867933772645668827,127825732763683041580127766320789865045102629922225418366113305184744963570783382974240760,11463966104427651807774432758451052516855519226,18824344291589245412144440638347263]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 295840560654540318634555145941939737174898209764545385335361431649769490803288857058742635672422076987723015598143210438090539939028316737295700710463396376637999600924325531090157255387124785374816464724888064722174109356547002539397225753504358101518787167159934640679113443948910754011216347604743207467857209094531812198118859557678064922434882218894075568411715413486393052345163218775714161753137071598290620469689096719521150744432101452340139126924035632852954929450548391755215667107759789798166333332597030210883271931487341398689805183120771012393269486509127532328752593714673986210087956080733916659729773607262496048431197680184677980279190824144337642819063743360431641490393113130720081882624695914899611100377691459917633757610712254374594989162033633713396991209354690435314181816302905279933050121096482585217982131205283432441751861359611589206903725024588316705052973500206683438745951574960495822078274723421045225293447311374489559376207447723293304218240242109853574982547208518508922465746045514592498588810077453368956030847095888152008164620996189068034783036023153523892259984197701128709621329643374148410475346763973276501770018822862545980489811291580656081531061025365642740909931609858553465056086717470336229630886581546487747627835858610399980107638722029183573051368298609553325372745134575707384603610376996589969327523179860791817776120302413092817969194834350000117432168672684961263884151394680847862910842774024476702131573816092376794090020492940524303591080216806160538537803029401750844376278327069294393067569942000629265893520618919100382560483495859775602430653643623367429232341079042663331147538676252600291610343372200135923009569185221149043689188469282525500283672492787565472222144845988503731608000569011373807063362668385699016660501396574757824188243357071248942289122978061231496300626380320412871011644555077996463729977490272276352652548939863979135208102457761402503634116008933109929087784932315266940215037352161092598461999412765504185167347294270844834498898410234020901299344064322694842167114226424648791859970963166408741987371694067251487855224063981600300836165689656234951065744722396808881894619529101975826729639084900275502497802488589596251933027272071882101070724684992366678051009120241012110753879423403115554850484518592339103992341510725050111250331392491706342577801170248559916254190310220525910914146242350828419757161551868142423105288824998666304848262857365199600288913004597282739060134526335162941274416182428538469472579509598253411897242996465046463418199127207744883308596477706888622208724639900765918583794917345687425216474013235904534683095186772989891503305147665346011834870001882699106325715675513843204696261889590604503647004761242390916219562454620681119905483567174812297045151818551172319199319159423969561678021540771232432876136569374002648812167132465322790433253317614251588896754446861600332791081862653706860033392936293550112553833679148856269353841797355943815048835630292874845881077336162976017700792)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [232513653047101767689814749496472723890227491915612204847830151315093185108109,10036544167209379842176495767230158657600886928,10304702164991035156725125017770129,1225149458320025195072752434667932272433298,4642567599481500300092696534921355314533079322534739158032069625634549128420915965531420115707288375722121387,422939871783523721771288128801953107668326663259993656217744185810,304675871025422753154603475,422945295297502810478884969864930738308712767103061673345546983902,422945295297502810478884969858948968829796455252345624286779415013,8478225338293008121285549322750650878394918816641787575391005855977929763226519613126868111989243,3464771155510482752807063858744333818479767164929778763409833562216959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10637403246700249458881368906765876058968350193517165820041094782967704378866867040125028065563251037272736024361023669775755825838660098022362161748391630893548989817838008887882646876026713765050050929933933210511969080253714957400208889132203688675193083633142080286019026878495138666036019429213510011310000915398258780444597615897431334581944212058834960170464905053285189572135282830650345626193312216123273248626683153891301660145429457123877400291591552189177001059815202303448666308135025879613167581359498263889759550570603722451766797887028418239134570141962733685280016584620709220371714288499183475021283086913081148148317178289689321100733879139479842270279439526757710968382578102799125777491438420008466718174471284231757525969768955695439359422503597707949469645417899229664343166959002751579078857107418086436064786924401880922926015036334050724029074619690933766522018085886426215434088425354573352238463729639220444907797247586263776567246575752642876832197885260011230270529493709315627369582319461240515399271807955428570526433816511026014727375217631423364299215240642107259326165316638956993809942169314729262258903798177601853446503208398628981974319200199503280993831045833171785636712671321060863035683981045532429382682030440792753866824244808706483748066829421112002975302899869602292197354334095864692971630831647487166417923472683964748259740521220944311740182810299304209634854664599472970103491155951776195844694893200239524146992007611960509124599403914592503395110548821561166901229042184328089553606958909629027211859552966657999356450373528701409152516790280466143833298292294329519032258287885121195681496619882202534878440251404640204171381217187064481414316363626067053171438621331616103335030064689515039323816307708840510730898665094714070197049490403735725350180966255365286677803923933047720516910710794720054992055195075904116466574464398885873237136468966964152059219197663083463583207623483853900338810770395437783078641725486399495857080623867991039881617299902790526475490022760729834060023534190304306310736230990615514928353155941871975539931007515639904775615705202072177598057864170572909918384567406939224286900572571274461893872979200808985392766239281447125322744387460111699834746201954168608562837276395941727214505801194498914602049091566091458198652869212190116869142456691834511855604338121760240540664510440525261349555694868023403651304900718845775271653472615397104822910007525689111372695020420175176165806837953400369008740583704286605400518733032205226927990871082976869213854381799937040317701116176242260008831196734295778423493612830659869309138940738493326809096657721226842763360260221536762501926122684956615525843269090971979194653091874391325137469806360639885520469742713785036026759373724509361469823410029)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422945295297502810478884969858948968829729963446696976963313867279,51628402230519513980103668017602275793422355738066328243411681,10385851542738602978499239236573948,155537363788545313400311292838186359549,305894244640800547561446143,14929596692195906993150097472232193,299839283726515924628970243,299849023607386843272223493,35420883443539787684618,1822460533715320677875035839243,156867889997223168094216697181403486989,374785747035486605189782287,461828554846755158048348945,14929656121781454110374215408589587,2525695107773648283055474547476,2525695110135119790055116446485,117291171400380378188986839405669130838108254542630,299840169314225702336863016,249914336579003946905232768219685198634,3783298310312817347042902776620,10142324031407546594694035724639023,2377115707429132776201392888624,1306833179064160693308016429454718853061427,229721881895328943919569716,93911472070385992778062734750339470909445559163703,3763488851832612035582506212153,3763488851832612105955277445947,217632032502421442363267900,379621450331966117467986749,165508034357877941549547489902951275326,31288920806856328878911,37488252021223999970116,22433835080338885352262,249914985735011543939480790806956743496,35421784130494945860426,10705577402895227031961643980859141443647314763,168827534217347835416743207786672626508,34481364113432920647118142201961294,1355837825962170399158381372958099461774159,290167877601823504884570960,270825949751560991858006866,290175846847588086878772051,24502408684908899884795727566805844,2832519253416520878227651763038,19960089892662723320120210279308129,84416120086088964778120943507185507171,85080734143406172115689785660422921062,85080896432393562271902303833058974569,11107110607826284781972492337255919161458695020,423142632894712304760724333,25962752060549764262578407898848110,10385851605610567035968202602879856,11106936357996168308141738079490894631991384948,3793203037191682791815397776245,5709682299035464655925693369731698959655410564,10304424798714567805537474441616261,696982703574168036743981425095202143476615,305885831898583260891945864,213351478877943934578174558548930468751,1399406596593901547714207116681291455798162,2515764992124459400963311672211,94229994388,16950613574683404096775558293548837881446439830,165508034338011657505090049925411642263,147559723946268470440102358536611830680,8276074915343749957855447611546522,11107110618461406980922778055868146856412978077,212796772756637965832395678,10304583293725960377582953639680929,217627899927345770741668770,29856974723799454220641849069542308,3723878398533872686337485446054,3644650234838854561046080101288,10304583310648117730904779124874154,139579116047406914187329197901857014482057622166443,9367540670339538653536834293174279831989434690375624432559,3109815400085126236027799542704,3109815400085126236027799641009,3119687488328099291270843734962,45749042318667342388148,34683914569881133915061,3783299521305122741461758974903,3119762449255853519696972192696,4090308651047897078217332988857,11107110613143602472762827448205795659154594750,618778016119546690955065340936297277799636400234560769187277937621,3109849250008075445639591140310,1109328481019049873395005070298,166171431005100277556888149540350041051,28042221911050895465437,156867889868458060900203347353665051614,10705642750403578650400452228272532886887472095,84415146411566400552751388912343620580,16815453408568328998111189150752115285667617772,980081014338009270775059137010055346527213,3892301097835224281330818882542,3852687016578092112534046907375,538814737213903797410416258039385511538983085543726064,4040853910519472292437958466545,3922011666748075786047642541042,3852687024548094490653291584499,3892301105805226659450063559668,4050757422863752956517906783221,3931915179092356450127590857718,33102675257948502351716419676806135,31885730681728368820354685453900792,980083673118519399100934949865848626617337,119639607239563780586154025749323389946,14604444243108451408133887284714491,980083674092193914413082402358827340209148,144702667943827738278441594613233673712557775297533,1099418907811491382031212059646,139579116047406914593413153331199614120171362556927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21481761651412578925823775914180177656323763836359868980809000473832247387272805728161324928212494381626229030030363205834968176366323752908981063295484847698313586461587583828074382731459952238461137685190937911971854956800011090435083615350115358794143439505564172395474201788384150841528257222865542922659942320438726799302682423769500099917331988079266113603433843861423660247073782219290572874114381008557206256429807256578279736674200646377135305095032774520934481242587337387852977569677324213347179623870143527342118771319213045083473560713498829920145056423326116413535682733364709491673150865363144690549430896189167458874355488258590003309041122076844271576388199502761263209081361957098010878089783169530855791889494497062638667321969325920393801091675502958854998967569949650795166810973355078417957167715626115111502528293108281237412610322171719681292724456794818695524564466996323532444185075719215196070033659916609739466156148369318879468909803165179651075002187128310504869891096328086954603965906731863846062741918853158235187735654977503162128579560445154809134868993984602619016412681582901729113828278135357987470956381049932420417091504631872599696465259539382739081392081091236180949918320523727257694228155863519383380139740496700324385569535752577975784257773160108814927400865963236241662294934878069942873858406099938658837417867658534971505060453214366285006487295646369956746874973869247638190586920514371944541798871706072113339326574934022578395743941289486855292491346089197642521399783912077043244826720763345773694802802209317858939360381671243446440074339140360015265221775551067049848620262916181187780393726236191404612283175610701683504255651180659218386565458268401926344951833803004351450578259280464621896194625896682519139913364148722895001673967198377424689645255127012223466666164810000332346247319363658981913842578005366812576342665114308908041865630850877076125961680781673002241018127992118323152194702052280044275808632840048081772036462373765315165848337746412710137734642065432583360406974333117735125557007714453229259936697227098078731538622855455170280593901173920157234606966349730391377196788448015817961074022219344374769510213595533875569173471313952456739036248498042569292408273276287398118714454865796950660076071824847619590640881021773778220521083634566615476239149326005877335483970258007405780436800656356022822593351669939737796285191382397478750048508639942447316005470758753296144528265626174510489037172790913262371947566049966454670008174257170574537679485272049894402730654379984662077334337060090970999096856110518814484458647743417093026177215880300209339453565700042750587981474952135786242546190457424902822050692449216105954295016440234616821696891915174087052224877567828545327419081821547188932249594020210227322844590496335314515255257702265378819425882732860567699967598858626480558319372405691398433437589579979860700519197664102689963868949473081964214504034872765044932986809559963150973811743445793934355836658661249650701325636012446668295062995803092457207371505911748974401500932513873597768657846206777865272000758186212257993557859815658546036713248527877783394400328551179167205071497421160858762492872864997035115147254389797224665643615080)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [46773717361052687290543653716889826498979113638923,268409573870058940658457613,383170293335367460637113551777904443512479657166281748,168165272978969400483782692774018194456,8028959799020063963227816162058742427321310234,20528215261982803525615111791057947,156866835014784316642124699513166896157,212686864880023668691468349528762784799,3367337155829698736953710189601,1377619889185985844709109853232639789112355,618780426428281920045116440202098392337100960665702151608871984176,2337458099824367543779434044577,1388477019642057945423347517201267591617701,1916702915783829464412121803398435084115127,11151646763342011322806147712623833068886170816,3109849250008075445639590812877,18093989320935847619412965905243342,769334107801040065052877899092115151091167423657581776,25962752079892577376419072032873682,86236982700962406315917021989124600292341467192536,32765309057824266591450,85080895838113426231216180445368458551,6302379018582069281301014689867484530322867396505555082606,2684071627462695511148518317423,11463851753598709310334759310614680173813570928,1176444520008299534294026274737923520556778644854807921,4248764971648666695385163505010,5709682305685498907015402941806039553935416702,1904777180582647529133493146008937697966187391016754540687160043003699295316516328,33059159596418252840426,2466234086612419232978899836395,6302379022968536680653253468571074916510360455789331521013,290169057761098659410779639,90989004078945824581412614447470861399034934468090,4179087949741407819725161962038040891664817165172235615128068372897279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1053358387787448410126889853336517548000998257871842177403754900599840863658457848155225105773096835073004122218007290700335501517760270189266991811963981247323388414449043997928258400481646330771980161644219001499524261438613339128651600655145549185959534118108948059756158415887704456221913694233260135195443516906339134357090044645578884484852222437519451158196225732899660316827885372927374152986237683074307766850799912373991873266951366164268714138232024914194171765277202676190942473974342462188612937836387701838874290476148929722277249478550826320662418310996192357975634311000555187869869457596787603261660293506582054941202154139961363807989497438143488844555947551553910878251934052628807925909179678763010627120796556768870854931110935962580098693140924752631568254029889137100308170483783771935440557417343218895963928707980272354885784242449855355262093538129176827854828995678959917144472317563508163927236374441007133536633303987927153520126911056424073106288542839560144618548164399064241337885206812058838400283123214258687754558313003983495589086346974281250239331853728715257350319069663815476188679049885830694132741586254984355761844637449056645337391034286467538639248156694601652605593461597725997171541624417692237512677523801790088940245363997575918385947073248474369993792094249338013122428056089052279866014748110193811157688367802470014010261917742051528030290024823175561151891252034425867869693166273121532067323064823398360747889957446176819598763041887304304031722044162463354306240549639192920582750345123193237773775035967614965886813792274866279554789749401967985005219089295561210244409022278105633014694926749727745552813872815305282088658222240773567509341637691087923025618878705455823874738509131764970647338236963544288739181236072393872235680904599521288475454194248231379120989781393993896106091581553297662171223260992058048159115633795597440578688230987298257137531684011501420704000711340482262063489370150468664104497623850430776540592789415426165428817377723283092722424486648971903464087536068398832707418600700124948962191371817365001721293983054167297139013930921833959511452363728573907630659828995600679622509137010031399631129931379728000488351433656702496501809987598858432235018452169444605444715109881697953330453660312070473722544593626569726607905251597283229059523560212525522211887940902384349136371573894808288690379652440278223160243233796705519431455800689226543723824916642113925546758964857651699048111506992313300372008541574809771309722076176516438165803750149179819058831971332537617554695270876962221365116914836423475310107979495613351201535841070997572654607147520799870792153108658375313272625174726169894507192844113134472830567282218429904236745060810635383184264237114711916901188167730070882600427459004475810942664501018302920099662544384615155072749967284640698570849299750888475430457799848897255745808596538897074085003566956289230789386313517630574128657055528518857)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1257883702847407272653900193356,85080896402660023916952910240332815949,1399406600569778733532290865372665933864549,1355847134452363548352125479231965225426535,1355839819479536582941381068806713564077723,25714123104289128739734757234922635151403809396807615132770198,1236242590072362033366382571112953186400325769807601582,5709682289066254677631677231211268719076351920,6302379018582069281301014689867526842726553908526669799347,93179160041660308606364491860975300928003737526208,1822439979614915722181572042689,3464769506791240155505179367704574043855151645197484805060800977739759,26043881727983313431868122499686387,56521787907336765192646171920912545385434635039779828745596622768468416824117611018709814833569686469014090194943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17119135415805794857378940163536696444440737401360375532741693269351224324777676183238695512359606366557425354895502281919142382587193547346801059098615811965495358287652910585212250190497711640415561107908103393073332620044994844530703486269778214402355519558525887599562743082923308823825140161393184545658647030297435012605391984758278760674400989670289353423873802604732490683030573627403124030538648728863297394185712525650977569471950637944233821930503985109982926985905017436881204156018909085391982410388290654831612078819229841077283708847096692592763183840690766056192569699498288530488053970728820623956823206004011939647520082764058101141803339217218463129931636488117815077304314612188613948584778573643503378813158353120895734109806492643589775478370432103838184566596298232424202864846496514212670079716760447575203826967584430046633396070755774763622693220690208609669100304134145490372305546589702638460644776416537075791544746715037540961061461077964020651879986594834971359757050379055415762707860424314084548358396217679095695341626463797775529441618956304903610137083599805485369418581501911510998153551778979568863581039487744567447790389102105227751267330016824066858889761386065707027263638392935409204569933458719168142616626675730351919757096785634095286632044947390642390837042848429241969178047987099402948091441771694362081749643461998353214027014409419169463347579425555092616745884954597891206492661744153486513897459482103095070698082620433049563609933879067869446878448328977187129616290564205535559116216681810946167664519560481400687228302505744403184175977242374829081809157442817686543843470583418505186001143030447159807672051726836636324584525223284732809852783977019951305607122397736666544429840261062528684128779839417179248256584709708631044439342064043300761216275932074604043832544013201383831237961470624012988151709013923907514448350759748235041749002974550456979481535799832539584829378392775985462668176753836707037792549177429273438254230100653016115045126509139184434580101798795328642860977384689237248664253324881811571951472438820040173782673740393485233142188310275341042891683213360184712577594205300427433478469091924126661113005714712205484521843664940233474304135090655258545301305337187933476389945055533142332781220387725366623015367678761120257408773176520268783713401873418751757005756543197030356609495575218233951684135412977343841047457265864702797543950318850468970530562079031843484962231101352642457498197785887985382004563054655101370736001061938503118199341546765818233923659790291317617740639542761523760623117360318935819971164789870557404445361303692037957262410912064008248997528274513679453575984697076893217503693317427759307753507578521481788226971772826393605120042284736363911348765660656904845611618736853513971589675463587498451395230787856823421035876320)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [217632180869227491599458336,25962682755250377395123677681917991,6302295194155214108899373293014725744855159924807453909035,769323143817775159777755528932461638776264639258730540,1312287666956160478530946508747338560446509,3070215825937757376390993780827,26861594019615182004317,117293357210999854917371566770408546053755241865377,31879288760580645822630,217627900215576146893906096,769333376291756500077218953782435384966424490494828735,12133042793893494594607088371527373485515088064,296219591114641966700994754,1742366690066757079198713634446748274172100,2371654503773125439661351061476475488080541155245819710545697864977847323804311750,11463971551604790058553810532699351082895122632,25962752079892577376412467714367689,6302196416374713413615274820397470340797338520061838532839,85080734143412216745436372754591621355,3763492480381300654490329719020,1328619227943653189253969730189225512018242,1170690981328400896577771025129910946701635,138856928720344210443661032259848856469732942782793,8028948916629488708463690276108129738785235280,1208826539343171935518875293334841816457554,1176138163659433873485695851937959815815507,696981374102753636903678039636835883295064,422945898463371457826648935028613896939418999650996424964658078041,301057360662522765765615962,28558900509164714169720502517014876,2297839180797813474023931683165,9024387426292149115675112204876121785485342576423749034340,90989450219105611668418170605099632236240385483110,538820583354279380921662961180010948271576404565959018,1355804594369740819814016977929560787657067,422945898267200039897438109964448070552642170269448587851777090020,696981374102753636903678039636835883819493,308312833789489383155114470,3179184781838457049551477842407,210649895676667734623068904392317846073025699541203579516589351423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 92895630657509384137615855378293977737593766312757165588471173374387204104710421628734896546855449968015919973472184446663174429739226800342417967794289077034505842176082841535181277709598080144404438427355777305947083775867347176326045982653831799593069435751927941301391808387037434011541216134328910047019824901155726056349114076539378632832252195579064365630856399886661877248300036508794907466343406277362252965659379389215938746832836125969446331840419911418793158824272334474360228144940306856080759934198876123658334951267203858494352363229579627527244167930294091476095088302661327640048768326810929785314245428036725826349685970337210594356545554545829585805169456883236495248109496516523318273058988045931944283667255790745652379394568744176814072566920705515969379726261020501755868616555773921227096923136052697449852303706237316861706782510914076116782998105643124457563766832111721559951117558528098082397084640655667324696977087032369321358886030332940492930154119316081178703918249456029693262569566285579695328743193995959444324154290549351061414405178952264012872706629384554506851332896991440771392312210436584572644242692301732369925171484351852067038993825065984050565420403984022687918536869127430423198780991654141687361617446473997714955448373874286889675481496760901615345842868055539857254729981567364126176285153582556921021591445348189683670863585410241337680956524463147212610104531350077086437095067488949561860058213400013795425327510472331916362768099498140117302470797172878620355129323452010861694444356539831509896789012437821178221865364238994966285802453227943689010221570677404851068864593438348118961415092698499771567307872211927088988512086894920708432780771043815328177086962191366231271997191005094950985892223992155698827191611040851085929974544448992688264198494546065352677774219326699298916066457625263369762924905908671330053999427655483256627965108607788035537941715510109676378916163116833426298096410348433740280792551706247390929581933196899412997318357335480463248299975567317955735083221518937531555886534030113130189303977733694214430521994385494416637313192981692526847606654540959360649162086810650432172286528062438198846577655026688995713988729825958628786637558615880600292374399349928441315979720200429420498315320939063858971516861295552789630690735333447449423749440235647583387581530460324110227077216334735559117997867834324303852369770198336574058589838552735113691960552359743453325985121266512277600277280926237026610716432792506618194124800456883690060457895709206024772680943672577014669139003925384761134313437652893824791479692878477908440423092712957217302170196044022864851913438681442715589953141366666348739487078960161985451865194626057621882864116497154454797193909992584618389961524020293980953475952622580715950929305534920209793929916874961534912299498710631166508757143536109644797853429446459877243393143467436129034446247094249754180192719986936760276738250916696643029292205411534233152866640837483436845864636352287362150084)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [46773672863008129773232949350451117808849588756995,696981373615926283978763201738396396331553,422945898487891366749695785899762135933388731593578050353028309569,156867484309427892955262775602414494278,3763492480381408787072150282823,270825949157147413696127562,1034578039103859750015131912709067482210895,20203726352386281938799843820053074,2248670961509874850176664857702510758208091,85080896402679373814301015759250825823,20852832871399801869550632661983845,1176142151667820928767489943151653846983270,20203617472901813588220723578151533,277162536461501907348670759184170099331,299840464966534039955186331,47410361614598316194374061371507325014896887812799071567160022,760327966080151339481131005330743641866792331318829792,19428593644249300253996287900421686159054406088198005847944401704203235492281241576164,6302340107562476950673283414510545009403838007156879041304,526859289203391141149380447996189729151819044812235548,1252388663348215642766907449195359068889886,270825949499359412725261087,252571494337902819915676777259990655777,4107749086650344227,33650104057087244509988,22716853391916786698027702912459569,696982703574217560394166525173456816284471,4413961343039824602679835324538999616962338868323808387903,10437935793404823847788996876362874633628296004,36159244926871381771501860014790774467218607643753311563096901,538814737303128566913334122455995024167486479441797969,16530282385046878004055,85080896432356078045114555475004662619,1125473186451626883978036085197965059662990455236404071,696981373615817306568941990845324203041680,13871760494860150426920839419245234446411768725,51628966320581042013689407600089860029148178899957261873882066,90989360950756039193486384694937269324947977282515,769333374909110297768320319007220852062226077124043732,769333376514763952062525185197792567692908105554633685,769333375979546067297790229800935329149347429411103702,769333376247155009680157707499363948421127767482868695,6302328118864099899478985601921053137738987743086382064600,36750166096499361031129,217632180797128090886349786,308307963849053923833488347,308310325320560923475387356,459410260233429169751368669,1257880076069948437562737533918,160191284693422927431203303131039867871,3169263123504034425896656479200,165508683404829534710952817289055577057,170826001046115568058140974776934081506,165503490523650002418703244376164410339,1257898205234768078945442571236,10385802025136883935279261779665893,10142413177599551355144972179088358,10385831768339709429784969992774631,1208809258567712467601547178664352701621224,10304702158946406058651975116923881,10142413171556249846133802480870378,1355827191813645970227963049278296416723947,8276074915343749669611879468180460,10142413177600879592720896649569261,980096303299498133357384048886734026646510,1355841817297328231272190839863339099235311,85080895838114635157125884663571358704,84416120086063570990229074940846416881,83086648671663730686843616574586758130,83086648671663730686843616574586233843,85080734083956028926662957475138905076,696982702518977619131554366400334152901621,2248712171553710565360928662068665895330806,65773996975153634300358140117807177537903507547127,150910660243705608583322929829015011349167412585464,2525696318617298680638604977147,2466261898843615301426419999741,153549960592523462425420799]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 59865147493987838767766702785476573018861528740745264584386068957641697185310185490807361824586522307551307929152283386077140737856991572454853558683501284849390821007574775453605518015952794998472712449805252184105967885187800394287190909510936411506201684491422961577373187283829440969296141999311527109014917913514113968291948149896012844450857083247168928792387749731040178450637930967066545203819476740476362004271550609498042513319312181063683777805414495764910885505124064840008754379740583017792848449526479857949208118756841859928066647106265736351818761299752685187508923136228445121507026264507157630018941217517886452391309745758615830547454432359163020793401328203441064430062777190586684820001901384158379305226421182784171625651229380656197576134152911073107567005551310060338852012634071399789209364614797784118077795204431741926830339406372419014077597711127730599360122404535729570335208701375110787928901982092810996029483503614371263197413969248750170785396752427615265502373865465251006351267968347629817987577389200841729948239644560478071611763319789122924403283222143811291638693367673033443500690481098359003316177374827044502292834647521302707625192874260182967535310567654309408635821010985538516889272091197176294626546911144871445034076715980149397802198200240095731950258507386036121874202613210884792682871016566188466368816989733187410371028525666379461088707078058482377976392026519385983642230568132130762084937133085240468574704563986620789085448931478931167435549973410380581415260341762945522690850215131955490029328045838941810273668017977991259089370320409063745392405595907899165315470053410491260332125125222725092773235337307151774223627943262755144195761027107618457564754849972737707313307618048578123984395372471067050525570292306702847614403339473794539053147055668881329766261953289245768076533477187200516155555398317350476939887749075365444972704550498822820314749958701425288109088479825239250019617248367227638969335393590722296578888386536994717975001844809399046975944423265349176676753286485588681940440479348363141230195244933818648730702689549816903271530331649282570859144677131883161564155565509754132626622463599039284527275196869088095677044705146493712534268500662242066168122128113143559954926157620667521145762797852995018902369727119992650922755733626034278656510968894181468129698457504078442166285902526856625822079468626856837845864219397761562250976159758575601364785005281986411190362831554967980104206148218686766295044002914406072319733206278789002912254206022614977141726316950448911098420146330687468466040657682589584364389119391615895957472457105775817946418838730936898795236369883370407654324209222926754501716255964821335466724114917382903714560302832840374059985712734437513431256689812141658108204838578590281940337244428809568849794485118704500147829165348382423164235387366916234418543307319674086094988474557100262253271231875153018379109836861753339041585273974085182893395545991833923622346546628889620579387778519290124217321915678824610457659446147818411774487764339818259007375125864000638061036115989875125226968259749222797689475692974110114605703300124408)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1257898212762012445133373875201,568765292498072773884719611317833716614334902838109193,7850815194895731525790035860021832720237732875,84416120086069615619327148086719849485,220051065219660176806257713,20203577850363389209749064449303602,2416720116099134412842527728691,2466237717670549623838492697652,81853548186593037870064481060550849173017295070326,6302328118864099899478985601921067644848823118636478538873,5620468419236390715034703530061179859747382398,90989360999756700030101523433663212795122599732351,2079890907517178506398920727015874639406208,51628966188878552627192654853566866473549734174641338916447365,25962752096825803082440887656817798,3138931044100571780500984018766552178211934074235711267982,2074446389646354356883417058697445433943183,10884026937243897532069148304969246812118623405,155536227834958226868817051710807221424,2268149173217337386396398953649,9024387426292149115675112204876121785485342506050709398706,286549217611344895998043316,307093723817714255209833653,11463966107086838174090522031710536336195495094,297428074212398826846364856,20203062803226303089422235743167804,51629113308450475752523060578194890894846121010370883030525266,8729633411124232055194836918859445369210905446402605032792,28383216561626007432060971183766463124988967443898910105504086848978199902,4468072241212073312,696981374102704119302106624425839918327143,81121816020803975778069534929643003122013058082212,51628794549377975647640522042013243630535928312633468841272804,20122497724709337245778035311519209,9318512830599280973760731847843042395595308761569658742255,91354914711628431731352161953543074443180746745339,159522126326467699004307513896973673980,5811875665336813569423976491438994119953317744591714592255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 48675814947859048316339950220968502674496357571673311414573530284589294723492223034639256943524396911694346644853752716595527603505972779089590327030317388710673708041937274374056189657675665719679923944204001610469406203694152838880920231355310795185316783422099522571143284905538589332897639425051986867900741399589260107937872961072373642792563978758699021142239672864135703790648349961825442738828522567680000400079115217149176877358428231153294802986567514028987157138009301812168968870742943980780573973352209375671606957052628598597811338198205850002955935724041690651492735531130108279555883751775050941094453426485241695058816567178799908028981929495994879587298087810662363880617277890055285060855009857100716486557553604285619382997622184711292755124029583430440975507524287551921722914997313328763253759717155388082909638673947205173259144632043951686456880108860911935444581610267072012803041281951650737641943294053166529216566298278083582192827653006986377357699730252745558125878302700918078004167175678774115373789120362951067965896976173808088779437997360122054809515612872243979738900082804056856255139493627396602696522286548198085147315943195518207221962941633743608935095990503049009445276530467023904088721149808051442114498378532057798834549711022588809452389218440256545508924364851109002828309558966150134137875206540105519019659978396351726583201458554406425167783913272403271221841721475436059134197325279701651513820296705171408722415566950569665012031561359419030733718230166963800970181205870766897482379595296036904132981929297686391119163985271557538980274508667141348004349602098728199531564768328567460639478805854673512846780260703301718352063923764058730548511336600976628493417457316508782963596302107400365045238207412815353564148535760427026786292174654217547239918871000779084089337027673747772000214375103855101433490064577329051409015258281125513746991124227192929925929131664089023997058919857456765880668638811584018096820306254548209282658636153431490776651028806786477664073407505746669772244152835234980892396033501102461308941063256948254806736504358682256785807135838798010398406841411375405200832904762426322147160206165373013601545271175967697192784089712643798121380513079246746678226241189610864734042337134893231575584210669028497623021790187631658870304370444822301257537748942702210627072079613624786106332493702188893132390753820195704040313099809737130411377719102789800207911938427510768389302226571800452828901799108769189278514290724718738575981408533927645004227334462494436977863442435674328393170293028229816644299554724128743851122358132336728755289009186685800469473856135226221863825756222025444061027765242820022043411322974682914648108026517385887833713944029203298869680822351254698535512069027653580554741678334809021426192512154524046318860109777397494826073341850984221952724902446705933952135107858778985539481252273391733800696831846834565545842732430)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [252571494020927305272971227283449620186,2347397886880185222362035791579,299840464966534039955187588,6302196416374713402729562392345503661163534576528009373624,6302364036728338943749103375679516480220314182834654717911,51629113308450475752523057254881205435646441256821206262130676,51629113308450475752523057254881472903231361573597068542257141,5405959721760425067325178078337321821528096139572721005440685102901247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12970252823803244928232146885323878267658477223544316546206247291105023181058013061537905109587911112731198188884763150931340198588932923366454649802282186823132580889119148641608808645668162195424672244403705488621926976441914637823375594514636469920412676119056060117243636103156581746103104307894598701500874397628149842755909624048846209251554693235752004374542202278894598834609711279899067280953220236791486959703942104541807018513433312510654743998208434089163287018163221083089291905191338318179774927733323645598037979737703738010482981955574162127882728990439585325173948732497994747163894746221610329174941679424660037355877476379650120968569191241866581556901945893806198996167872655020143905254386807884479938390136913418551259441840315586210042284108335098352575910243535828855202174864736517995377472862295343477749168522386383050854558328346923403061140588480383234115473992213026701256925375864874902778523474865078485129161210437706918910732762532791241091679609104987549797899843797842198187055646783671450386849459813223565327668613836834033856359424571804213105536625448943449752321100356006554681078006833744265979948088440429603087655923788228241767692573473641432365624693048581557153666064488228425516468085854838856176782582375496748520203315520670580113625488656702248336529135409972898697930881938617650652189864496531776699921753478859337781991177065341026988082395687902970852933150531635573105193417359828856614574860061304471064173659684607092049995602185251085007019542008552275577181696133881903437595550158405822084182040944295079608479337694912964485248224716275580978311391320131367405847782579913390959242345723882204597112123759008324797542889312612159565597161072208324404274476745050803748559202829692578875460049516443200467606308338364337869541020818566216129530063491114142004766288032348688497119461016951752222432065285831962158396678476123093030725675624431002276523126793458672757252895094910091292551254412602223739633331454454975969952401959747691709855635189670884821499930911658300016032757325586329644463241211391190101414523304384240855257859795522401166060065794854774313107407241185358478400769280521115575974289684588368919174000393239902466504857902421440290485969269739223816376088685316901758471682983585982582776995701544635280037877196608959538209420465901977766723746819417279403332206703279336598650574978665556909381321923879863077946350776913013373196573135833888921308275047137381519282819642290325817315991136561517125561229892096027880125065158151858687123541629167558120306754838381723917968561991133078613947401132832174354812986013421557858724611190088757940145658529838350702071278800590977221063266258140707587043359746183062363092396009099114739144298617019506358880831182319105943669262925929905174636522289613617421028396614126529243845220535668389625112650356973243325)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [36160005122487171201888775132071231905115367417674780659427437,93912587281867828416372751772377192617334430148747,85080734004733911041550745019358292113,3109852884902137712962876287155,2248670961509864946656350574660313175959741,36749859820935689578708,93910044675688645284268842310694247305968029182281,3723878398533872721526152505675,308310325320560923475487052,3109856504005696956998245329229,90989450186435845987719397835000312893221753203024,93912587281905719690060125250666755497056217082203,10385851615281973592885236000532828,168831428380554890646234972795497261462,336095397918854265183119769,6302331112019453153158857243401113726688644706936806091203,166173459780896683451999504693614684612,745385576016485431128278276672085924355262810541566411,2139420334092844190245998307788,2297893584083135722607916263886,1208826541371472343602591231437376753707471,33797804220431612357072,162184396292547004707944552948542613969,6302376030178737443713528358466877579082981604132055034327,422945295886136763443848643683869918653019908017411636427671349724,15603927260781410531929712068602603419290204872670480064932000602366941433668706413047,422945295886136763443848643683869918653019908017411629830601583096,28383378341061708000762512054069570415697939502186608564499413377228614140,6106192649493249666779245401088460288094845384086949341695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2961047260348311507825780691378549307967303237454735249951766399040209228201441572452537432261953361798093668369676371414651752993024047739859209680230624745208167643036569139692354216048306498661268630972613138707276242186222585925018385496374056957732996683796073872230954043202272530913895860645348820442852179008280138441242008377703642456594767082483695391630422536928185596938457278144504418495265578864968715123504812851075433860361496237952763211445980200540309055027426624436379580483573645496874959728462402550946770355603236184939066424679109027989274645903506801604717450245188376275395957351746346261128101628753553536850271625947479542241261778937115728429428559722935111849342662095603378865540405550694603366860083500029347931414338330531211124491499541711300829060687683422944463625693421088147989868999367283955781166385669715570594135893181600375706906847542828173273148486442468790703344626783147642440949002322285663879879355094075719675551773434933616501469601820492212272073230239886561857698258365336639048992100531767408727650279192012478271584039619247862620996519577490976640777518001854913658783088631415976911838789784010523605885785429258735487459156588925184157448814703285727973750225578873227289489700912001752313246782039533050022188003997944837317087643336240833874517264176978174237899273457665730086865287569439062437716571920743117900997212952173959671134103847682230337380317761203680682300585706398817474706172378950350574765115640653976906227856131179068277927723927803438415451086521704207075245985947165773013563974503607824912971049254227175431117581649130869679647762115476097599247089988373195248474931355886304698042699845961938498425925061242942181567506982994654616404419493033918716517042583631240908355913919912855297524811969546198952808375063604704365963517918380818945652459912454998924623014987296451207017769484895003137393222637331012431681638651142336610495649297698570844357620993048306252767225914165998064704362941106421674243779627136485316614610146819306883930848502516004785295845468077979343351687008045223636324366330856697490530566189295432068645779591059359010427806429953164928637657126910755356212401514945081811540122380573443732227147462075887605552639682070167650214018787832577801738200368272314320282535464764297771426353549292219925402357824323371464411345870680158328051359643538562960822741439656831276425216131353980528080056593684357248149844153863951379084527812252998441279154058581602811881054496427829150422573285890290705760101688249491820170099840570067835699824565571810765511865074427772711240064960953972791346507774067868636311918819516097087421403551888498733270664275379437815936688238537917907626811696469139911290295597814581758323424650947936320764789872493963197134713319540022114286807331012146661191030813173823296042856901918859333565739389328231439468966560344941924300619996332291689061314387010262093053601058016388)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15603927260781410531929710863276458606598695534820192768048522951665308405112591264265,1904776276950855777823451106680575079243816021024155079727185116155755615507884629,3464767864098824435700171050372766261426594688958845061921988229900886,1383073043468622901684690758219722881903215,379621155166037741365799536,718443523547847454392939032523296751230839962784639601,10036511498106285177663404408539437300270639734,1263270388335708877114534888688628291742330,1263270388335708877114534834645432763296379,90989093341833595570503628953021215202697568463487,90989450219102949561256134289119029401571615713922,11107034379256586033361902234595493069436103315,92816059319229527116260257928587479015255075891866,8578337504905347704546880012867174987611195044571294622346894795598317281510302037807261444647605,90988870247249385587947681484948158321966448257722,55319334118380539562524263939915017111618750260638819205715579890616213791404420036770759620164588097849984461512,15603905024177148306147872317434936669090264355091703184030108355062383305924564396758,1904773562521624549090316444999381917613552214021698778852662058244918171405298414,3464771153100149344982320508791863349160938117319745832000866686511856,2466199027173480712359175760649,1355847133884495706830500555033456481544981,5493098633904589164718479220708197432862077876183707560910,36159672096968040819664,11107099725436683003659314432699096903087434707,769311085983241372863890689790422600874543514794240980,2525695110135119783458046684117,168831428360747849574784901040959826904,1257898212318335824243342093273,93912587309132961017588138003563347513602393910235,422944693063535143165344962184649755882523927282369020940002438118,65772301927931174235626381543414872001402403695591,3464721778320722437676279613617382020954878836817332336918443141802984,27452034198080778841066,2416739461273719729719708134379,3666848958847235217732023874413960951862928639337375431318643669150704,12750452033432787433084342356100828617336303808082026106999696618363015491540803589746663558097919]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2188174438378217765449191287556716433343255437074130986028893486710989992628529826409861285310799944346838585144276798043316483757499594304606520148360183316732928207692599581499944555974732217916090252258700202188710999928068016783109756751832362710624190695936254132484384823787131650443426166436706994732632149384978827360563545403200114187062789451759267845404380596740555875866262650150685311124772287540006798536264925835935333459832289207039575878086603971556351433390345811486730637242742944701560371843956843108411874377458499147482559949558998466376567345090693160263937545409453435526665247536957753095611135750802978554399930613186430658424184626238556295971038216431192288358096427225365792226414267971474550650286475737610689096973767484424042824872393538077069876889011157988321151543390127803817857455182233455333035051107380388038617257801941650119975379016152554821953950885233813692305251559842532679522510849412857786094198388982279450897633696629978182819582212806143292901056967819529251253473479916361609641315226673522005975060874607900198902336909139150637248302872439679691646221346229028670796395700372298047962079205611630821076065165816199727335528119829898130308391434530979289442125620628299498601367658603189438302641891050102481971781732399796438953235091520444993200542097115241337188712187807861989598621655034690756958299305894541502945200200458393350471600223270513536953152616988546317580508848381203828241254744436546235023636732708933351860568895432168791467464298518084546404084389804036319642698646315554050003244066092091658309659658674551286259165500426443526185232467935495597424784109793270381977791215229956843612703222933017065805544350720550119714669915057163487223652306245898387834292685722946956143856660431164423107424145968433056118939482701650342408225740826799841129237223614049465899638300065269209016928368420827026087283772662170529977878967207180521122879993127077434605916799147352895620954626113149584042934589770596742993464996154661945279556493434309532813229790240911940010861394612527257084167210485548271056986706575904010061430124130189347762735920417270363820102699249448242366499051202304790697632380055910031057041391897743298083321500312776640796486589438850456655423248412260493592559452638814868596133140205435229855786691654825019806464914962861627654788124781709861899529205535133402688914779995643857770871443572791339973080119196926024109315191620249831788371820363478120039803995728421589024385194157883095591171978465767459838620477884051111396823657622508613518739449080508486152233256005076717791420835272945642259409663280405557976957003639563751414715751642487802319715449862570195783375009243910193514312240583276466764759860374121850850481151184233280428100626401123128005230844237709282391562785648288544105187346772780381772237315419731403742277796133782777197075076878692618669023834109421434108642675583480606235391890155167718347119004017222586755545698760046078106157248)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2080014525801965721247528984259043729517598,3783299521305122776650426035237,1328614575402279012297484686335626452806695,20852704041000724124244798374292521,93910044675688644148424083932122789762734402481195,232515309951520492881265590869256451014683013577071031835619953290189992799283,92816594537079727866219324667251414469935744363574,1904765419123287286197549453562525340408348319104689621806069216850927142669560887,50624654595790076081210485991175277487156273980578292618112098,1904778085208236803223053574170888266031822418938614404483763682836885139299937450,2139382854588531024339027537067,1241493646080764595533048503130544547867821,1904776275956842522818065239979827388205777005378601360701551290353303598952000727,232516635369977502902263692639601781429174287290455791761485043258104342293794,1399406600569362782052313644883595249724710,748378731548112407474945139406019847091469864691969321,1904776276950909702653299153477581459353582259361020922956745887433377304911195601,6253327191578092208843138889000760728447069012655389421018,1355847134452363556815787006370650168896988,2592650814291927070103845710431908458360356814630065882792837455626621011702243852034961744006889060680214849348741017082,763345603949741982091743343854475728228875854327459327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 66481259818386334023841773042118077055532902086776430388422770042609960055640388912633549560414369911496396032486279750702358189485054795891600890552938952766395677681524243668414265986729588088819554715351444154351187307200719826609650738948125992437414045006737156540644450019654444840658455564327078343678914099374788926739971148417941320758692126614429764138603073588695882100674656061046554063708852524778540173311345676440236725420211221789259791184065759605111066638214045001361082093682989922614156409366542920807450070155178085115911589989668895829898713080263249852605740252632029477773064718277557656781132228032572057226850578921927925465179361863818165181131171568152230226213216289511493274180643603030518494012172776681281548225156475354740693852815635811789980272307022727999278472912411287727743977317603776477898774501250649328636900123431529623573035655892329245262824508857127642298269698570555828768107597926387503855073974511295037459017542791633094728719508729496801414855869877588651939700829249565321200962784458720597397175747933066760053830409230436303005234437885409067804082940918265919464471421944140923842229476898241805116462800043573010979434605680319804168406244636125306352946804816765437270398087475618988226893893051934999579185348285956400303152127879214418970966452982681678773044496868499209937468607104497060169679365249087818231899128171685039908668025963297762057611549431187631056825066165048542256905518217656867814814907096032579270615670643488350500845576455172615696454552664399280058657015187842324527822584195586681673650243380624899666892131862318913335174708796023282282219134898148402753432462278641536079783321650127148352820642046739451962482305042264968504496398097795970794851721184228626519278151866759247760742057972917621214619599820347677849628090360749175259982568704060427065547795607445265391837062166683474001354534671078828566592983689445222297202986772774440227946864205708104431228230173543495041347794476642655631154013867188152764845702664166114521957014987149624765949970893158849639940032124255242400122224079626762121501250616686969390498764212029428449951462754160491026588967658824939377793317050908584801914762824031890837854144568482864849019158057376460394112530830817906420150960609629824811916961165052081076180613917961879892847902264795556418828409036375096658195981735502522697555280032866771753326518858881617431152328919474558560009794281681974342868501373578124543598245670384100209370571759301390113332570439093583860269264329301220843272755879443950812877447776125052373585243327486744871479017786066669808964596413760048790040662300105841201193225688710106175664656806467027379902934191572392398560382634321793488972894960260563694473595916634615009725513034007686467428282228436049979975169421082520451662499483526782773723269890833109139095009993678163655041825154231394022326172928404)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20121952985144752020008546847960981,422945295665301740286698263197845031014939837545496401429243277213,18823957992635425298685299568193446,31288920815652421906343,28383378247256698318401205740266324554617082506684301736672731564889518030,156867484309427892955262709609704632271,119644637415812899026881236542655213525,20690187310120040440507028309946331,28383418785908579470723366898353132744919894986933144404659022110965805044,1904778079907075510365286992732515628670233466721406792803185880997543314346389500,4413970327987229214692900965192196743426476245476375998461,232516635032899183736995067637689262930887232649360237261031958427263715684351]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43130601315046238160161954971294994823805957151646020704150203609249263867562383822909284249562848615086551389025277468616230760976335999906409532679129080395941347865098723859959990427278144731959691882732800970310112785658272729281424209096981717528207122166493814524482624815361334116653803387201081579660898369889121709299393974723569111073318111036449719075405186341982346314822895081189823744228032025579058243298060963624203914692513860754023707859262208980758735949348583226702873510464175928640874576099774337289617911274497539623169912839977628891101528638283755780241904341365914439275129085539497462720846598817902355701523289026360095608714942952649089321317999082964895545587541251218488187390397746162171362882664990060215749971442718076061392250528076910558702737402312811999029840264789611244591956851169377199170205549168328241821939389280785172218593907557195969763553184325028452024922515021157979698989736975386338908313847914338367227748220068160792037178854160028855435799883012579455386356255626791928997761757118475864439484576640037118620057940549747548850465959033897360437446054377306915792624725651069288568570806572713161285903023038875036143723448708955329363451776922225988286122050634684593001085441990007319998315979406966051307103729027066258715016084376347390533666250207823530124453766343585706703169031450893800829189401066967187691051752145283384315975936062342735324922163209942124735557617696715730807768006785788299693759195040812966554588035351360289459278518563390986777230125924170208361386878758271602179310107463823355308245291164409887501198580435085586895459146017190572104971990987943933848839926312599058807177003037539012943619590375816744175372074907944731821497044656455821216869548839228882407685263492022043090749539859568125296474092557702571190470261920172216713599313755814722645401833900142971723726026267696926369088266781559305549447766590261334194203238779530190018426799591611330481537555726583714110457441113148742311887771018909421929841585761081039557336924045204314330247159719731068239359993687845286621341504848349984808289544627294969433552797908367492326453652844455347191576016902168530088908319980598281132684460546712815997549032212770072197869556557071730818705325218086553124182341037449048469602763311019232851335732136697233102209710236910528021604348386247098650031424948171408076989081003323688963227577611722844941989102960831688836636449005919466975904586340462833108168577005335220095914159901615106489581192967575900920571080974697519905780921259499540277840027146620015323572442047277180498515811079898339504047577154978919413314943529801314112216023481092146087534574671301224368935112312826150687540939256799183524406470304356955864356542395344645846486891472354718304187280381752372053983737576937319483485599098807160361939950145000732528947864337791541994490866428285484244116302681671776105)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [119639120253725512585563374763796574375,1904721992009544775340759269357795956081132882104272408294837991177387028354347177,383170292175554483747653374970550822780598038802739381,6302196416374713380948167595997281368627659259808278557025,76738991254134389039796247067680256345210323833075318873895281,304675872952972190299074930,307093723817687866930770291,769311085983241372863890967088991400709637706487869812,10127113704334950619196780080748165732237146098005663560055,3763492480676610742041685406072,25475944480814817207829395441791354,388082455365773622042767740,696978714916436845672630346131976739402111,1219710258334838891068355997659837873009026,28558900509164714061609924083757451,282307260302708494266796130059843261917585327786826777312607986578722237196269872193766812648290727168085058538188041434905653732,111412062303227852331228736523862181541406571828426105797233087501978102200823441714098687]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 546443037801497250469372142680152443950123916270339502596122977373522750359245716833565696807612766908904255479680130695765684085914869786733035383363302034955276217264525483332683080584684060743205008396812756968718740113613467782416218920477841530967224672916164630184667948797437444186910290635174164631811042893787485194202468422819788209788657040282539684565920759812057788438010026961443970413998702299092917169832736807896230924674442889534341899480812835538596084444228756609258639401326586636070652460249527827609396702038211842204216933351773980272092174727463482315203078214763788913272752058761453470393339657405351625199733835142767530742387856048427976151063154777221686732120999308042667310502709124669204458960442624713001870461368184908889729915230262305748420954305633951588724841398952084377401898127779817259921804347852532280860525193576688218525844031344300040647871870756713153107137523801654792471389073213563476375522190751361135129212708979599586056222437075046410484944847165034879344721667043778459900407915762156671549950341231795065746226897971585599048514301928472295892675321403211777785128827404429306164695675547331156723357152949192489629200028617530053678041536129266813621430228617329279537475999025534833052651954527500494709835143722783615852306922550094674789705233844225922869734708205593049929904605494281879794938529733342859254229155130385201629159380600162067691126602443328975586896620148752512597524659578965815992973470638616474588566945382506137216905280295252678968229116582712996646108343369578753385403610523677000057135185280879893949549738982138665429255974026808560484164642490443808621200554187248019567305019194775628088488053672450739756749376087879422608959207183136952329291953442313370219852245057683188505699504390130284397354727747379712078508940610040987346317326231760704822712539222932494276471541967813194099904293089127411878908346373978026243710255464187223286845635732177896758380954847155853006037984509304875880637376893386253535046236252810247856605507211557563905791164294196969089961153169386856452222041577596180772389945925489630322453273709145347125706938077104062080987727070085080585323939079926861714645387110678121782005511552787642575772736597247207941300849004580314203583314743094010689673910404612921721515391570102878315827641929349737285962224074757707545497215291380884074887354152115901139886806701798476705885100135656353845910211336792726948388325630649252227174282055096343180511354984025188333643011742005353501705992114604275754319761168522978877999755975661545452131642974807985188929570993687056559976736063376435120937774759026513759448606456813495746347727286848657152125626581851605904386381151545599818192795626843254616448634202783196750806831100881924067250437141897338594507137992496277810549068906811952264680116207074710059549367952517571047854343584853481275193)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6081660745293284043076971308716558285165165627811518395070,3109856503562993133414639055552,769333375979546067297790061331076851182864868421055223,25962682755250377431154673724076792,769311085983241379510274364745761885818806060645790458,93910044675688644148424083932122699673149669028603,459410260233473144847774460,25962722369331634563323470496051965,276870579048012423661761278,769333376514763952062525016727934089726425544564585216,494477224470672968324887302,217630999034364760025215754,217616240936559645824561935,3109777922941762106782305301266,25962752094399687247816815367074582,119639607180137822701957342467982635801,14604345177679506323814398453494554,479970115536131707408888604,478761189788583469438874397,475134412329739581914755870,4040853913323791790981007422239,119639120253694075939136567565498102560,14604384811106233513545798992409377,119640661944673836107468955099709125410,14604573000958105628775851455165219,65773149476048716942665507265016394831538848805669,119639607239563780586081959359192445734,65773283362198311309103615147395362118160777982761,25962752079892577412447866098561835,232510008790227633708588777997777826670060165217759369846261939829657041810220,3464669120166117455193233117497409665679280747997976842565776273486660,208713946784002256839533280177427559238,119638795695550515804903773300941992776,696970071039894946382862043457019874259785,3922011667781435754128893981515,3109834742898240070094595470157,3070233960267827496788071068495,1257883702847407281449993220945,93910044675688644148424190318480395594436854068065,30992789678531565426005931521192802,6302367047787533280539500554813550318320865500968334046145,85080734083975371739830841334800856002,278084522940494466478912451,278084522940494462720816068,278084522940494470773879749,304675871025422751275332550,93910044675688644148424190318480395594436854068167,3109856504005696967994166817736,3070233959382329738054484145097,1257864355311836881521593856970,3464669120166117455193233117519193054155333588947247229794825492411339,253908023169185268706937721962045551564,8028948916631598079066097270030942906126578637,85079273245348761317871070309357368270,696981374021574437365432512788460351763407,696982698705835094834100370023654982955984,153552027870888401300796369,73923564006241539368758255084480946430001625410191478002693081,84415065212564653396971846764115833819,2223465046933019137628650594064919351724915457970071010769746478616673010745258978,46773717306586240529583034647882011863333064160227,10304583255039596334212659381973993,5709589710994398601618888193412633170004653045,10142323978210678118726260724511735,2773053392567967126222205531128,30505942512520507894598563736073209,83085918386032233683047832667863659514,85080896313528341826275293399736103935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13178411758705485540130108813269593945319756843996555307712431948632996783577826722137164872866854493669057840451415389405515804453516005336744465242492154539985019612744937875704287570396024266269836492187164172690698290661242174681184661790964529550345239660062268975022857200861951760395387175328840237488773429018386900157106080073239933793978556457150674432859615394865467724828227203613336444288292058605630260405472700312508870781123664630335715038115428607630208098889168293557204020148802300314532810297567575610887407494861338117169942868599046890802060775118521763438473794966832555282730938061405370205596541971511787314938388757177837778687712656742264895880528146066611166496608715151142602505288664243901205144802897149201263623357488436118975368512607305802391496507627941965145895362260478088282665468778226646174570342825720026615278401001465986802134221451016273001469119238010301742026874688317075431658426461729806396353075557809963685860816181067202611233577695999496854567647336706466292874113673813532280467205771814236163408624075912331704265095700677218985444222388244926814049036212058017195513452361851900620130606669584983423211186649435832118822170489697932326471445306105472986806376457032476810278635587836375502614438294176718032113425552582860469690051647880818813976812755739112095981369460830920401341712344571261210846202632649761806936002425286792836256606272959213403284225530276498574706368350782270107896864543094272796827278152870644578018309049208693667019688155260885769225937783302300188963719064834297308277447026810240420527853799954983862595699531511383226706685787507256643689922813871935727924810036288859929543110626190340402881535359980292705097342926043607728949083877962503647204663946868196969822019975747821015667825335054871423538630959493503262099919724890065599292525868593025472522393980360008403799752385512539164558442296903869263718545556965466549363537600561500944546845334606554964055046277591622283577097226810296802314165438159575730063006762613418769450642804665119576556562123591970553308601158910880890516760821771729421008955454435800516529506080466355911832802822564721982269649140303264534239287606940124686848702327233832387923666264626214338659362888833884156320236536935019449406140375797405775304734903521729753596349005646368613303512140555254180996352323572642255515804957578191855304739023950035430668689478052927649631895052766109894888691941751853767920810640192197996008175881924098950363795653600281395707902447176580465070674653689791664279914391451070939427620578761014043759255034741115273263218415864718176120343594618169452487289409682871988817182203895599896956056036351588382784091334489453736084903097805627532903670632577822149187484849012845774815672276116013277308233941711775449532172209996329535812054930349148148057470925724371168078461786472653373413010442731055803512604238762704106148765111606151718224544185858457338048808784975103878783302122135054956008869310068944656519780906814477319394167741015270530009842338455570973027201282758907885794033951382100147681354460808142916427690983973848015905527535828316323912)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10385831735697826784416850179437575,270826244305052593585828902,14005848080980531138026918202046365935303308388,252573928583581989430317104130395092086,3464669120166117455193233162131567170046066765603871840584572959896696,119639607180135402784030531391344325754,3109815400085126236027799712891,3644650234838872595242509939837,64482802996219972035335932492493435635477141685019236147115147,6302196416374713326500992693616695277609583334597564740760,304675872178458608581358748,299840168900026480161600669,83565192271795481423543256498042325979466278117701931077416098,10385851581424229206165167360881828,301058836402145420894844069,310731275904600404917892262,6302367029883692197439608841403197278242293041100917486759,20447125173569889634198540158252204,3763492480381408793662777603246,139587412920971526744002568364074438639161967621298,3070196483124643542324197962932,310731571484851148498285749,25476509113260109115542214418543798,1238076657496366618994812564663,769333374329236476096641055841519297351334273169142971,310731571556908742536213692,310731571052505584270718141,310731276336945969145459902,310730685608790046212240575,249914985616113689284297324587409618113,310731571484851148498285762,379621155274132930663101655,93912854624030168646038083783456213866184012903660,85080409535702689889463579377669158137,6302196416374713310146835560580252074601267226380025640205,6302196416374713310146834911067768528664516015975442593136,51629137828379129606652211584266047564660559891625287332181419,5567651920008814895608405758184086673830406304484618318208882304791997,148888140120708905092810284173901149630,51627593042941651570696122174625894075470442011464510982632896,760343311847011126584826240235829944231230080744961474,14006555826428095419675884380261888324557977027,664274385007897570729283539275122165593542,3464669120166117446203171081662680391563746608953171625869080022398413,165503490484016572592244331401792861648,20690524049153539466041433291109842,310720501114399977167795668,9991713963190083723187901927756374290942146020,769311085983241370867451953465307932642549240607716846,33507808469375222360948313726891505,12716844955205615414178495431765280607579163172737165632742541981631870427795512401814718910477823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6686873304499896061029301324942328748045360143405189148944108292934983033393579257273872600117004606511632217109287834029596814211518859783995483072058157083167653451615607452516791285994251680785005719774903453527597960131051146644047737744308759077597873967991411302011578397015887995779284193742974897471621471502873849551752401535322994461886443583250917885406611071822848968529017170348201031865516107608151065933825356222696673887426685163633990346404946964883942456477826762806856426574633027929236023861480414190098155567154175339065893294203645168183847053740980939070923247174680439325570864445969053543224268532289317433093913183193475613666896157501478075027488640825058906942731402809986950972506184441269345823847547566572892821153138093303439740502653829971426879795091803025768605309426613714304779296618564300870734675361717276526006391693730064874350669713233217646036161571570923986841957809148983495474859291920669196408492904098527710905160288073071637268165884461519210641166210164396921380535862927766722281058744933364341761910648063795955120754317729170433874760314059976765815831804786971990298960888321297165714541776694227794644124978888060622452245618834450247290000952610436634690226184670615731665495717835052671647452727363206753094970258623190362542813109904717906865721952930080514589814889547622397907941059707884367599981100579143854440211122106067254593194301312492795220955355297051714692723901730575360441465360951710951646980955213087402828681859769971553900619834049213900370223342409498658780107587846826733003945227252959654975859849735858911045941862855513817461466469815805133318825988313477592208054713193209827309784914012536627855747322525268137346993581241682179736761987583794586846978186681288302967144177139460083486848583575455169251503128528408917417209566380187412509712256304558269087507412543428331865588537466571689402658914451493938635554852441649956233489494413383166873213116962147613072871405930089368450480275731537909017704721283738557549929944052772931684180469090982335356779126862537746171154288392417407576461580973188024742206352020883624679842617523187654931127554758407227108209699754580395126273067713790624338492313668183895327211304310061394591792512160202497047152638591044206316641153787391047961908098534760702822497671054808176444254859234451141560518801497097328395294927818496040132043641105554303931221003105049490294710560098294062316345917015113061518587822203317454663754504615248967878452802252429834813730385085111265007848784082635751968980104742435472370369003456452231772615619951925761537536506942612615375933773168248273891109486028989754041468125434127556663825484003733363465840486676818964372822117100079867124222984998926740560525583329109812238366813926277646212536942479140241739408710078639686699310269128378898521449427829019463380060828648052316565834774313550260011929806239047117126253257172184160328738055511242803357435171066009266971998800288110811956095859533334610824166676641447721109719674989249135026059488720947544771840594472346813493846937110750988998222800693638339572292937597846)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463628500450273914078850230116546165305423464,3464669120166117446200978516952695114710677626696254048034459472541316,679645009766701037061438668562809262076024380032640619467525174984,11463628500450274102355749336649121923458840455,11463628500450273914135670629208276455104886727,51628990708807206481392608518304931001575344474094386600130539,28383378341052065023754209133241289091144178240992681496555692038892206076,1383056427306675917106522395009759316981759]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2200546547833523313192761248204829423674229549126194969657352229690089395009598822737687787693449176639900879522979531219601595083215697405620401437923491705920935303407229161940399978516625646039087140547290115485414577349592862404812636482798799780126842802193873977182112051222114295805400954075133472633892752109954388059920609861129166388058328116004096522223104689793900808152229432038467231111470075446734197225020641554265646626192946668038141302981396007576735560562852998751332885200088487402401423866754347347464654376348334867490619326622445119849690317429301983474362891754638556366267540977536264242919506841798063135595448088301158335050370266354737953522822241444957670830592563154918897370894629602886829662849954424965854492286362330366758175958336252123356065007149963870906473866399131339154169107167134711016891978025265613508367998162085369738478804848680605143373379811785680959420613496023853605426416928358507024299603981237437540408334021312585095604814594272749971886275275938602852528879983303899796154467278565041916746966112640198590373829283454342949870717473906366231273586484560140551472545853241840285863530439276009009239374956228074887045177032795118757744762052624994139431064704194748498745400824191939199335416260413163307749232616220678237294750833155927035339261098549496361485517330746129455531739070223711506538966494314393631463071881584069353589877413854479238127416829252280619383182910837052740433077979861586242526225407485433084415151769282591162490452719888328650864844545777134049969183912292246951071399499074013861149999722698094796494196519793867047809716043911079244651522228441237995534783186356543059677757241280684401652203856242791526024330721983698044025077534754852795719175004923662439972273615154750724964295532393448634092549898665942497216671915860516152909151319389975963482625295570650544005725125813010982554659460539766539627369363350896257526554636754319837533063198783056463475169663976545155423874242897078054085970569029332123675196950680733355482727879474047449890094891458886532382094835134389416411366413362111067581298181328471898283472075227956734263888996369365668203571772635438131781694609518455455735968475814156738957827786127272781197955273672877584818070836131395826019857902466936739905508906315894196493478781219129136755410379635490935598468043934696561902892758034286008569538316674860372457002704152002204746911833689951928029032043549588979094800629371946388130245715154440670903653783654932836353669167851888232670894703587293135722452093197173226410954478765515725887454342541427252469038383623311913464838325411091061636172890731011483760460351814600461990095379655449233341000118795390267929229464775070129249737916876211304460421260916661587562832415338582722185981179938110186940356933639662190717046867902812632330125896861751126049980327472584624070052525167194680263158070765518171518097731027520493)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1399368713433871327402203397231023701801027]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 68 s20 14336 (Replay.Compact.unpack 68 14336 2545107561416785126847524795517042497755243038814564391154438648049958220620245901599092521086321081351094194490083968004057042984674270301330358387882555740961808597683345847791217053838246811270812794986431822142152824080678143678421019846125543850348504007774938299546177266019293149017734528726325717556941588579009727980921290352904442838172820835980)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734230558169767000731922012276343017859298229105983488 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14403
  rw [show get s21 14403 = 231584178474632390853426734230558169767000731922012276343017859298229105983488 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426734230558169767000731922012276343017859298229105983488 : Nat).testBit i → i=29 ∨ i=40 ∨ i=52 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734230558169767000731922012276343017859298229105983488 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734230558169767000731922012276343017859298229105983488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734230558169767000731922012276343017859298229105983488 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=52 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
