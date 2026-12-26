import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348867587))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261243017) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (leaf 97316511015049)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138)))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 17044242358287) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 122608365609119)) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 105014031999119)) (.fork (leaf 122606218043535) (leaf 122608365592727)))) (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 54428711542787)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 98417364983939) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 101716705222823) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))) (.fork (.fork (leaf 103915728511147) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511141) (leaf 130304007577765))) (.fork (.fork (leaf 130304812916909) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 131403519221927))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 35737416572945) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030849705) (leaf 132503030849681)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 8855301943827497320616) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 99517816152213) (.fork (leaf 103916265447589) (leaf 103916265447573)))))) (.fork (.fork (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 134702859460773) (leaf 134702322458773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 135802505339063))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 9150449853405299277976) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 32439015923739) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 68723570860077)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576082975) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670172895966150788) (leaf 70)))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 53331750363153) (leaf 132505178579145))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))) (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451415)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 134705812644005) (leaf 128108474179749)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706081079493) (leaf 134706081079461)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 65428391780423) (leaf 61029808136231))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150634525732254580904)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))))) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956299961))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768189))) (.fork (.fork (leaf 141304224653533) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304359002353) (leaf 141304358969585))) (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3416479)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3211529) (leaf 3178765)) (.fork (leaf 3211535) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3195163))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (.fork (leaf 3522847) (leaf 3211559)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3522861)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3178845) (leaf 3211615)))))) (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539301) (leaf 3539303)) (.fork (leaf 3178861) (.fork (leaf 3195245) (leaf 3309933)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 10201653272))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10604306462) (.fork (leaf 11678048302) (leaf 12080021511)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080701492) (leaf 12483354682)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (.fork (leaf 10604339230) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12483387450)) (.fork (leaf 1138767) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 94568469331996))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 102265050841116) (leaf 10469629980)))) (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 94568603549726)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266661453876))) (.fork (.fork (leaf 12080242740) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 16643981391) (leaf 16912449615)) (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395474433,9395867650,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,46182978195471,81369497767952,151738241945617,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,59379265671197,59379802542110,112157434417183,332092513292320,340888606314529,393665164447778,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,94568470122536,217714846175273,367281180872746,376077273894955,393669459939372,499222576205869,376077810765870,393669996810287,499223113076784,499224186818609,27651248178,27651706931,57720213557,62015180854,62015639607,62013018168,230917039886394,230921334984763,195732665831484,230917037920317,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,459649820430403,512430675628100,477242006474821,512426378563654,398961164933269543421546568,58794086473,63089053770,55033827403,63089512524,63086891085,34536232497912903700559,204530908565584,239715280654417,239718501879890,204529832726611,459650896138324,486040249208917,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,408630210234900743977504868,32174977212080062009445,208931102888038,261707661021287,490440443531368,477245765029993,490439906529386,472846644777067,490439904563308,543216462696557,208932176760942,204533591281775,208931637792880,490441517404273,486042933760114,486042931925107,490440980271220,552014705430645,490440978436214,481642737930359,552013629591672,34536448719079703908473,244119770468474,261713567125627,244119231500412,512434434576509,543221297156222,512434432610431,525628574109824,508035312357505,543222907768962,525628572143747,543220758188164,244120844341381,239722258862214,244120305373319,525630184984712,521231601340553,521231599505546,525629647851659,525629646016652,516831405510797,552017925083278,31947657359,33021399184,31410196625,31409672338,31408623763,33021464724,31947067541,31946543254,31945494679,33020809368,33019236505,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,274909317206192,274909316681905,257312835670194,547622564827315,547622564303028,547622563254453,556418657325238,556418656276663,538822176313528,538822175264953,538817880297658,279308438048955,266113761120444,266113760596157,279307900653758,279307900129471,547623101763776,547623101239489,547623100190914,560817240772803,560817239724228,543220758712517,543216463745222,279309511921863,274910926442696,279308974526665,279308974002378,279308972953803,270508584964300,560818852565197,556420268658894,556420268134607,556420267086032,560818315170001,560818314645714,560818313597139,552017925607636,552013630640341,4107749085576597719,30507002302834934255472677865918680,379611858025047785011482842,3723878398533908715133967536348,290175845748689986590642397,295012731564574974149791967,2525699939344351588941450088673,25962752021863400147132925538177250,27451673835331179581670,394127675786517427570020585,295005647204103767823323372,30506011840789485172599468301488365,25962752021863695240977312612389102,311907879299243541086212336,23909610725211147210993,2416152819,4026765557,10469216502,36780085496,38390698234,40538181884,44833149182,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,129756063437071,129756062912784,402469848453393,411265941475602,398071264547091,398071264022804,411266478346517,402469311058198,402469310533911,411265404080408,411265403556121,31289353326164871090458,33650536567599693697307,33650680691583862575388,394124871286943072905269533,33945864629959086248222,191337842970911,186939257491744,472847183614241,481643276636450,468448598135075,481643813507364,472846644646181,481642737668390,226526510551335,508035851194664,516831944216873,503637265715498,516832481087787,508035312226604,516831405248813,25962752060549764190503219527389487,2525699939344351588937154498864,25962752060549764262585005237047602,2357267556681259372349974155571,2476167837747515523381427867957,110874169654,86178107703,26714110299565811962169,379619974628471217820340539,379620269776376397173166397,305892768649057683332469055,257527913381994995692802369,2079965361398734984301899256131,3179184782133857213496648732998,111947911496,110876397897,461828554846805744978694476,461828554846755158853521742,473913975381508598435877199,2476177510334555939557612818768,2060145022143449308805405741394,116243075411,301056917940763964056211797,291385511383846930658562391,461828554846805749273661785,278084965896596592349352283,31288614639056880046429,3268312835528038054057002471775,291386101679666085457367393,102823137635,85080896402689045516132031130746425704,113023684971,102284235116,2436495720376259463441191375213,297423793991242605182685550,308311653576219430940381552,28042366043830084112754,229723062631056051436032371,102284431732,3773395991840173693419877044597,696981374102783336584288512231770890441078,110337495415,696979375635865440794415236090395668844921,478750269027835068952154490,484784271504135513069195644,102285480318,696981374102783342633197795423551758406016,3819501137640591746,308304126367774272855937416,2525627403204806843238224007561,162185370026511246986551563982979010954,113022505355,27747218134252147839373,3783299521305122794240196153742,8600633083084024076584563507335571,470287788290532664729211287,105505984920,8600633083084023788327799076557210,67797605706495997883648211980384342430,301055294375075096216506785,664302963572076130396118206641637491347877,3773371812585659403319760785831,1992894264339822927009259099388007521128875,2416744297419774144189433156012,3723877189608053071708579172782,461828407236833154376339887,3763492480381354750471275680176,111948763571,2466254643222392118589914288565,301056475002715806500065718,10304702166201142054406405964435898,37192671763905632932284,111950074301,284130628156466261864092094,3525797111177821447951515521471,37634727005355653272000,301050276302176920407773633,284125610047548079492993475,295012731672674566863458756,3723878399419406515654096589253,1881880445346907620353327534534,46773449806549502104435078530350984275945695023563,2079960525695456527984223687116,302259054529800367040696783,297430878405763610013012432,3169281252668854067275066937809,2436495720376259463441191571922,2466273982050450724810612576723,36749283289814641971670,302259202175839138057359832,308303240906033336071000537,308303093296051949375623642,37634654943360616010203,114094805468,295011697718145550341771741,696981374102783336584288512231770889916895,302266581756288516842918368,37488324078818037895653,37193104116044647141866,3733781915305984538622387294699,691534197451538212190534726467527252087278,33650104160455031427568,2357267558304590876233798455793,308312391481982579375968754,301058836456188620449812980,3773395991840173693417729036789,70456386216624323759461067773664432633,115170382330,3179184777706134175467579642364,461828554846790351815905790,30992789678531565930422283925426687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2278268261651661211849048617765061065924386745917622238621344869601145919861195288692568129839244801935956367167453387837848317759487555308534876518435140608711954753062027371906650777551356215237647992449438077836334904104422901893556626660431281045107540691259550313110772640789284505757289219365994955442549497609379278707774621813402179229519877248672840752023648523775116113894017868342502531240650755099796900871272796686980441773785969825191137283251099859085696719205681409580301868026307874531640310174745183064954566200620657335542867453080407494347030993242102777799789277053850184341206157112023872020227425987069786148954415256280902596982240163400209352198537276197687084724860970982462926205238889772939081460684989794546762746237010542174811101841881889945893594637225294794868550759244457430013060205486387809782812815025730320149885468947912729967073069585487205095046030143204590238418266420325081908193200601312475682625375387846087122848532634369137357799336984285988023267654199893917420572235905699512382246048465054635471805896911767737046526764989842303359702524044086815558738770751227480889115521451697298460433951416234979397708233195183340554741245748816118873707054474615412443997711458628043223747453867130163419899158859403407083818223510014118970226264128691786820883722060559599599020786511415836075665194806350735208671955787391238682762913247047461290310059555395094367078689145920156003930640290200433994698024917284486476126710447793451194674661741932316359758730843255217442936620451245310235130564636360564866352914629522400298544526420167453111225760452718191884980064982587218590943907946746269715416029600494322330336825377177688195740176769992764633194574666157660701185755144643476406559943751402217116265099955664023193683595406624326074979386334565226705271529217676207574184755166239878080019710582187812577408881578348501327531418806858927285045508523227493311806253516537072570380010947646222106647718968431334122713502581082340163485729272097425431397898355941288021599770306008338550528436203073400239868948975395080449414994320648986331181191317331570859791966522367063398289506618115742863880811321517702331363375328697421005941301268674218077582628521943561985799057991161226369547497821142183570280210376729033569663167762268968817871717023192264917422709275722397225281668396845996232752570398475106298650017848942966458433486020145830208463955639004594580923315671249286308839996357669087637231916354464206470478032771419952423098220343682719489296160983826977306155313998377033582118702807926920596093294777340329358628551377315740611419857141141056211575192895943184175305022310118667927521506831040693597059109902457331462618898596405438605650035623825319696336951905535055633375345220989185979965368797900530762738306764563311877206563818712387091587463532654853883546956906139010586811463516402740016628057799820645249237608830988693979009656037918674615095930043790793354410953886319335583223192112432930137933104994632737445619702995791878275758495594356453272495826410506655450852082434303951173327326869764272186056829042489080081492005478781930625210891767145601388754101435473694009118565011231758710189103782440885797997449522099011330629218259564192937092061898849590470464593696694834007082421765971941776271074646788926262815025961077830623541653157590594343261384717163683249774184361439722626552367451828326680804471623012538617986016695904724087294869975540038038192601599925512942103508511335261703146652866071241543132872196593498528104144993054465354868959379436196867440604568781212329863430777821559529114035816938983684107577308940657730229916524748101592711997353443333946502478098363464653385607664212687688485425254521784636549510731697109287633892944986699069647484102831360669810931583446172794833105727920407793465862137635479921600567481456896900244039646199637607029104630365478656192279485404113188819454491656514160883552281236127813500202498785141015944781812756944729711436672266463850237667958998172340017856677046668902386188804730146312814885644523136207635668354391353825624967973791644040781271829236058072686697388727973827843437194269625382919071777609120581704971302878289078275710905087137219603321703626364596819335539200476250314829703245758232096358049557383284860271944049142653377209559989642947737302740081159713331347458)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3783298311641415349487571767808,116242420225,479948568225676996370371075,297423793991242607867564551,101210690056,479958604479581744309408266,400169500385016218778800651,70457359891139638563532955323616924174,110873776655,115168023057,3733781910583005487027845075474,30506011840789780536677421982454291,308312981777792938081489429,302259497341767518455140886,24502240263406274219370601326875159,22717170333583424789525594194350616,2416735828444972180940004954649,37635771961429442105885,253228318989209752806616308309103350308,2436488466673677722497690833456,2416716485631858346873209000500,1257898213499594034883698889271,195868859424670205243167288,227305210955793596409877049,303466651661380148934578746,3723877189608053071699988222523,2436495720376259463440117633596,3723878398533908723922275439166,3723878398533908688737902826048,116242879041,3733780710070000138483015848514,1862074615562820714623477649987,3763492480676610742045980365380,2436495720376259463445486867013,30506011840789780536692826153062983,85080734083956028483959120700346536521,25962752021863695313052498836361802,2436488466673677724694029636171,102821302860,696982703330828645146361929322973008728656,696979375635865440794415236090395400507986,36749283285420354081367,31289353326164871647835,32027223089113253712476,3109780340941191465814249509471,3763492480381300654491941311073,25962752096817538850997489246409315,111947453028,113021063781,36749337333016075899497,67798417171261757632956485501488140910,257527470516024240295744111,33650104151658132509297,2476177510334501825987165655666,305885979580639835958940275,305885979562621034839183988,114094019189,305894981663805400258056822,113020539511,110873252472,25962752060549764298607203038302841,305885979634672033417990778,295005647186089369313841787,302259497341767517918794365,2476107384224474260752938898047,305885979634683029876970113,461828554846790343225610882,30506011840789780320504639868670595,2416716485041508486718147039876,37339633152170875228806,696967412583903376551116235834102146798216,24015571418791378817272311907095178,3723878399419406482655862362763,2436488466673677744486849548940,3733781910583041515824864039565,4288379048182891878979671691919,30506011840787714231125196656087696,163514598081719703039442565708676731540,34831632655246777520790,25475944477188039748974511996179095,111949288088,2466271563903663596975080739481,297428516934256594264887963,696981374102783355927101626065837685215901,287123632921345234632269049637967237792,2436545287220325404174139560609,30830530401702795198825277953577639,84416120135595684984141948115236295339,3723878399124258614864468775598,70456386216624325530816945786311742130,9317956058027188911068416241286539404453251273538647954102,32470161148251430589112,25962752021863695096846731642180281,224883225155995071631200954,30992789678531565876407674893996732,84415795448678549124518348053125010112,454574999821002989960434371,379620269776376397172642500,299836625972093283296219847,3783299521304906568672933286602,26043881735241000870702729293337299,85080896283817780883480220993607144148,1257893374844260006642536714965,696982703249669311892161292249144396911324,11330128950169420149906244120977724748571054823,138253991942917700901246200487795954410,30992789678531565930450872033055494,5709682305686148389784761010693343481540088583,3397361406975901446277203223878695853483101627219296008656738354959121,414712147810855180853241985112982291653673880855689374680998712102,422942684096836458013698730274324454014129323623112401826805060561,116241961938,299849025120578736619819987,696981374021653712682104382214966485324768,92815524329979949211013801630134252018605925307364,6130718568842716715837144479154074700568412177562327127019,85080896283814154106021368309990036460,81851050220015208547935144741121756041399902278638,17039511726281899785819969260763852851593057267,305894981645791001748050935,1399408595628895308519738865868962559824894,255106667433782980016149503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 483748879911683394278424333439072294004893571036469606545016721136974963512911894475029194803952358311585769200270428534252686799242772172224962119347297056513892612879159382837145210630305355494278081990359686241033642285688248919500863716002906696271466509007795831440560369275089295565254842433913395125601842762894456757121263502053350928447024600337977486937249274940686336211704995710832097485218188391129250202085974648397391971171307400290784639882809548778545313074754848968054177326168333937064374728467304921373072479001362420506701991046156728121844294196029713404984022525877295616302274483427215197610719302608068458452420860815687712954825471147933475066377204864656754425658668424489618281118843942957106497814238663407166437253523867688703454992072164942358845752011640640498739180346947821828678972820103451380592380709497984601346708520553435148053930344142830545452798883943663293062105899994128375509572587537790065179845699196226622720172859671789020660473027612006386737194499773148382935932544332886458019868658261814957831481072493790713255422948064604453958163397584249679327420587744470182421600293070988649523261394821392818539541761099214271315272180998646919767436985305682755343508795544105609453074110458705044202089956590966810299404236503693792976935564622131343424475467925451415564800668921681427975519987233812226249051790952619409621028440187443711794647095196171102560082351505786258111704787984062501206294947468714942606919087417902830298632994090793147099071002017113311226579446512372494506419329296722439441460728081327828763744926202510834382455457160221003331059975502845277631804323177369404231782580335737470940056086420305987676228288349171690736161351984412847915741558048221775510621528461960226370574049455997456119262969562696514479294583256731267840168428515782378088694314427457677012511286429957604029568817001075179790086483800094640602272504761994716839937249465595084513323393230011297541607205651956572137129088075409694469809283693966625719144286857657641523716139202709648327916740882425922084442692728309061451315836718772897946732616678453496605273792746115572249534474105833537747694403631308590766586634989131664726103621081464547349529648609016767332725402281814706337539317466689199423247436674431459327486824291465105499871504662088444696634373939573759441795263517752834516043031032539215195805559277651269793337294505676430887003041161029639095095685448079366092090811275862092812520698795956161728794065082714339351988410887396928415410433591156900572810862537054492162359031648097276448950258954755002016219446492678959000493740279102666760892047185754597994460895714462882007568323746912277924650572270753706420405220664872310840207486503023620761084276662555332063997211084233600261019742237121568716660757810874452521655424149611330308249575759822709300499456986673799440579061225430247061839913683639146719208354492150408715664225530963690592044094795427502516733137400984909877074103532350564400739473741930790808567175890665393043428107484893340489759462393941831349359339115801772648284154959903244839062809216548511571549764482375001391682611583113820199964693161897690265240415649166436768307028830353567741760522315810708053207574989317143656474420047856083813736271545937999469869796760534973086980841659600262669368920048283035627564713530)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6302337110022618790436580014438850154526057274573000152294,2436495720376259463439580763371,19959772940113096557003625862894829,23909826915584906826991,297423793991242611088889072,168166733312460863403999149590789297395,33649779844097590301941,35420667275173707650295,36601258895891119215865,20284846164662158320711406885868796,23909718829193849738494,166172485690399667443894345174160053510,696981373615926245292694270235690526577927,20284846158615905638880020959696138,383168100815253521239532163320635263188547134939370763,33059484033738884519181,257528946796050265823352086,4540129834176255262,23909772878986988360991,32321614270791040505121,37191986873674107360549,25962752021863695313034906650055977,270822406301289403860784426,51026487177589973319671845455519550508121281896284408018507071,304672329250560597161809216,37191554706249824998722,34240472037204135482692,3793203037191682791817545258311,3773395996563116707419159270728,3763492480676610709047746139465,301058836672403184003355978,32026394321216353146188,92816461042988595641457721987736737729566858646866,25962752021863695313034906650318163,37486702611429177890133,224883226236858982200120662,459410703171527897864082776,212686865117708156677037263273415972270,30506011840789780320504635842139575,25962752089563983969364899496498617,680637185043761743939122031412482794526158,30506011840789780536690616122512850,1125473186451626877995780006771354576774523099680019933,24015412928616427339378711030011358,422945697596112927913006332046648954222398826397941744438059341279,33060384698677232178657,2416724952245188739340851320291,85080734133502650030519274997690799588,11330139853836081800205657275473718019600815592,232516856279778855462971011141254102329569765137165461416610425384458313930236,418008380406102294608564548323754096147527198939669529345102059007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1877181833219058288353993113252944564303924850553491742472695924083884055105042917699775520000412772651830595119237057059202803979196542577601964690613549729455439917974352475488510309188318951937201042189260660136303203491102108632815566720572568248408294364872090085562212313114927139452172372715189410548934840979696993007065941281623427817989309306463649666337664389910072618731439708403542462935144011432897320932404259575171023738492977234806755054249165471433406477355965175859208757338098565850954122084496673682014601539714553683053335077611000233487567611014524666591201822568594127565721482572411695783315466887533697971644139894755387687068717457109752099886529278047686801162635684613232032982605282962598417699479113171972513943124491698910507638241807776605585032903410147320129619668173261175798074132504920879270852808822744539940049025281099382080066793799325957016529280425593356901322635402632845351418262828161166332177684439878033079565766585968063062648523848914773959233434742745996171395492449814208601203489836584079105504897570884957390401555394797248737431533385500315294614533207079987545890742627377008305363712798951246066120840504792775314715878494086259349736375231194355870887644271747382453978052784466857603715765451871005673880912111494618827731145884283566783520724954861971841331187555720166177354224516154420472616906673394441801028419147546384970867356663298704305185064939596485534687273793360976093074150394751893928623045426881071824250309534177220932789593453639600557083345481714329317332372797028298687021832360326045343086707573558887207180711732394407573522789725986695865432370938282305414936845325960797520756700611329748002197581048574081930931974546799313301833541262925120449364138355420106782854200982892272990593673514219704743841317843423981476407739047887906520191509646676433165963626388516414271343689407346391813441820042061932218577873787011262467091995108229607444438474576752282796876641561234110418781085047960836751797524685311181398593692993004165076946630907708874345693256215906377991858781825997109937754790837586855847462315602263167386714876342041834605798781112107886245871698838315505914352828137097357570725046124352883406668566964612232669001566421018840699051218889631469735934949282740298942196134877304842094803604845317602320450619406491290330236432388552415320229842502737893317066661477901494450593227325212974712763003390976513449539234637781879807007207856143817310233793804504823444805829307659709687100474429246808334244555660635195906573387839721634144385516044281382076145251775332346255455488552520423538866225273331545200319950243362188178061971323927841407249919883837369200644558027416711187792132769630664950688575793570182363820349282910728828168380033594674398091863577033960660839017710983800447100928811867914760252927699902090135973164336467938130588495676550004179816000293850939794721679523856912197134169118107139394142364968901356077255718220156497690013651598912518493118417191866658140805298480701851504768888794006193)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5709671416650001142840272022768066078206072383,25962752094399687247816819125556801,2466254643221347166923028043330,2515764992124333251796575065676,2515764992124405309390612993613,2515783127635229215281160001102,2377133843235266624492458088015,278084522940441686430324304,2377115705658155273126285284945,2218658173032152608243228481106,2387030109256473946003744888403,2466258271770738283597288838740,2515764992124405432535915304533,2218641246004390461198912329302,2387030107042054009225672005210,2466254643222373994235138283100,3763492480381408751883483223646,51629113449144123657910767595816984241336383633343834405869151,32173968282603196323425,32174472685761461818978,27451601799733551109731,34535655966782998517348,33945143970446965806693,34535439789602838222438,34535655962384952006247,29517817271173190391400,31583672463447323907689,29517817253581004346986,30107896891158669956715,31436639013189729228396,340930363327552033328273005,442483380261475680100226670,319167042135229309839873647,355439244482743809409619568,423138205676134613663028849,308303831273901293110204018,253902021312832249476519539,297422908529495076428682868,308303240906033340366493301,279289906697023172663088758,19554540751508868847430991642236546,297423793973223807016081028,3783298311641415378067088447109,3723878398533908730530352502406,3109856503562975099229216085639,2476177509596668168808595822216,30911660032861337989466484223645321,35049271596843900279592537636476554,84415795567524424396280674722102875787,493257378863210619048629902,4278463445251997265129083442831,4090301396164705704361229620881,113023030930,105504413331,105507100308,475123491568991181428037270,479956833592163865285170840,484794307758040261008234138,484794898125908214825686684,489630601404366731524511390,109799380639,282920816586768161509873312,282920816586768159362389665,282920816586768155604293282,282920816586783554941097635,282920816586768157751776932,282920816586768158288647845,282920816586801147127142054,282920816586768127417882279,282920816586768141108778664,2317687329479129040465861416617,2317699420803900954982858233514,2515777080644479486748745668268,2317687329479345213251196425901,2317687329479237126858528921262,2377127796244516895956285658799,2456355958758781233551977092784,2317687329478804772491765749425,34536232493501968684722,30255578934535570724531,34682797512225863112372,4863988760683452087,25680714368654209062586,23319495072034088425149,299849023030893115283379902,32470161148247404025536,20284796639806441709928708836300484,1198451700629332496592531134152,4169536812676645655879899420361,2416677798529620899475105158859,295012731564541987458782924,166173459780896683451945461498086233807,291385954105665107338073808,295012731618624756815861460,2416697142818690463010056738517,2099742175634949512620741105367,388084079742198385351595736,30506962616218127946426125511300826,3819512132756707036,2416735833167861145145346496221,4576066273292424931,2317670402008627025684533745380,308312981777792936201656037,30831778316589461103425851427264232,270825064199759061132023530,249913038346299138246847887147439757037,302267467019816075650635503,1881891329073773311748234581749,2545499734240176183113789085431,156867889997223168094090569998993856249,2476164203885642158507327035130,2525624985795799388758018594557,155536227646769579642156153874609477374,224883226236867782588110591,308312391481982578569746176,2337456890013122228009368131330,2436525944407211570107343935235,264782796933714012697237253,308303831273901288814614278,34978161647371867461383,167503012097160015910174668602534074120,295012731564508993519982345,411048357058066173695497998,290175256011325970941253394,696981374102783355927101626065837685741331,308312391481967185406957332,297428516934256593191147286,443691420259010822885676823,31583672470044662273816,24015571418791378763220315990955802,279289906678997778231400220,2218658173474874466012257720094,1812561850579875405708351379236,163513705180270131314024230653755332389,32173968282603196487462,34535493832798366832423,36306615475246240864041,251482546107898734146000682,10304672454428764718536550725424939,299847992103104139846981420,27451601799733551273773,32616654085183168976686,305890702469599640033040175,3723985993964926174641591162672,307100218566825491315857203,3109858921414632362678089488180,2287986436843855914930518726453,9612937585880030404177053209725538007038655396531092526908,2052667653387236356515124800078343146805059,4107742508908418884,2218658173031143797527308801861,166172485690398457189837095243128575815,696982703249649489134464017534816590239560,37045314008291889780554,295012731672674566862411595,2337507670653596706381431478095,1328615238961551985236105982890215088199504,265995560126495510560413521,1388516896887678726222996641882120607733589,275662537807290264305571670,1312271051200812572689651131611051885205335,1350403942564537833399225782042702287705944,164178806342230369147424784305559050080,144902403591351316127886677234905126755,15172846946064592977805315045988198,1350403944430539332438731522341208832808809,2387033729982698209565729757034,36455018197933184128876,1285060426603059688524797302272658282256238,298634195532309352269354864,27451889966313866499954,34831632655242214119284,25962752096817538851017280992876406,3179184781248089192591434487671,2416716488878935716590216943480,35126023839124121130875,691536856150918650112532729344155108448146,29518339723916216670099,1372184672503439754331684607323863545419674,2218613433034261641730739705755,249913362330033684449547792764007028644,286547741313379242513242022,11240887867063642683024572968393409881541842856,295010370201167567220512681,34978918342278345529259,696979375635865440794415236090394057906093,25962752060549764262578405214033839,3109856503562993133419739551664,193451598171349688572155825,28042438110221288937395,3549179592655148981,1361287663909043520254777381361671472125879,227305653569584767202826169,1361289658887129437629985866436475190384573,2347411190672011249859039205310,290167581445112009000785855,295009779833293012843763648,37192905966481298560962,2218641245414040607644678232003,736385646435851453441022134830014390995975022057887690,259947093583189105867265996,2476177510334664067738701993933,1361285005047542411262503788263600477312974,461828554846816746537981904,3109856503120091105275994413009,10348711021246370510237513185334371796296538068,301058541308287839143499734,1361292982525234388692270779564035243087833,36602375944750834128860,34093618750726335109086,1782829525577892162237975369695,20852842772501821809555395412170720,188614860848215382859585505,4143813095423580130,25962752060549764298589608973473763,2218658173032098565047700035556,168167626213903181131345639724951934951,3773395991840137655824617052136,696981372966780223431342817348940668377067,37634727000958949562349,195869006944570802757834734,3423140386208716784,304685908990807507532912625,3763488853161210035830299432947,2466267943767591010989392140277,15416493386690639870343116580034553,94767126522,17525824341162468728607610947966973,222466703393909317098969087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 543590092789884441359579547161681623870509247520025002703642648835156854694863934398467013777915213670966901537696370061769531602337979314929377121301645867410439158642610534226504076567099711188943092177495605788239825696208426923153884003030384114751961720883694690614020932239073475439623618294560047651986318124918456165040796911470439678440107831672482969088911646877509646117112049776830917485625381662709495319478455700695380486270102765724761763794931161766293701241177723756939167273294387635052282185066491855144962907643981748246590092172215596642431042511939037315591564601069802102711922170243647443560928817561679997298269671156357703109809631379642185982474584935104432102403914931612838687194438550609953595475860045654324883958597657862412112228828119607716357282383158029041594871685420425156071910470447712800161072959780091432538448774748061191951894277904749046087119612030061784041926781427470382199237390667540676129476687856546006425501127544648519534836418103638678813027705630322973173752240866692611662907674764885970381547877534184228700995336916494235669245895644604747440193016995965990927171036125002790526803729421920327487620661215951086955208188307438427168264802149902122016806084638422599350675133072204240837702274421117842750573324596679255180886036123090313180827900725343921342618103311467034603501469327988450521389150519115947017365790236934288853675437558390446597396296371743981301997110651232727055259222475939082132773325227628996719052114393792223642991895628757349296004926501208038498590915063737936013498924440091552831240040719686086195561540754808354054616099776077362957378536312444971486840528645766072009394079710780762783155303014162588041385996498974616867195233623920500826291702668845913560970026202746802397045667292312994587466787594738967945048402724504563858831642078271040213451629601877590654314676797748459547652265378440718097823936611845524003566828092528333368188393418952602990123561406751569434924816385638037674740795006198561408281501256247507771287294492419208700920404267614513780323265879134233281995956775712217649651209456044401862196741924972043693983719582486257247447588097448864804721533211394433288391910501790341099067790850500083083769483924828705196879835065819423716959048801304812770167024905158009323699660654327440221352063756752229680112976113736281708097365192007457377610418737351499802178323020472392699601837372887654836519897276226917998307516274346280713448795088261051092929139057767164482644322446322172418964037383622768466159807481779213303836244906496426028739830465295521645319785879995712875378869028685340084044493216989951205808792458306893901904778081919493996949521731027007617881133055634862782703536988119957329745442067874294126392380587038681182138137670209242241256806630037319076566283907938597414810515010640616602657866583034838861652044961363792178412775211247606151778343856440293909240399425357355195412751792797843107163568488354783374828555081605722914082898511892654320064686442040633755064735815711917784124322928428602095801047310466416001460453465352849937548632153472284156346569314764164611907176863843885369463562297636525992946718153808428964677671447643018946989685577044456128706785113785548768987803474628831645123207551429953874087139364864948374269864427890598909755211893249783354984924360845456168828621636779943749056674788365433681197922460015076816058400039106528682793782709224124000488493569498085026608876445548633746169930953489417224142554035636385931459463212663478304000744736336424498989632882058014403833127834233996040398570229021097978428521875967093967947691009382629888360428883024365554853551560868182610164743346237839685856664367690580551006591858397379980990597594212331205872847043779147045054521019629759595341412060761588)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [304676020545159103629891585,20365421138231644363140675460995075,23204334450932379557535878146889733,33059411797997385455624,34241282748907394603018,696982703330798934589699265315005591984145,276870726549892051369924627,3723877189608053051911195858966,34535439789602838321175,299849025120578736619821081,85080895838114635599865756829499791387,270822407868612443466766364,2386991415807583766335438624798,160191122354921565875793736401976956963,295010812923025336249751588,2337456890013122232409830594598,3109856504005751019983640270891,37634781048553328580652,631635859755516942799583184777927449516079,36749337333015270103088,2515764992124333247398260119601,28558900518836120726619945607927858,25962752060549764298615998326020148,1604558906218305766707298179126,217632326569434120623265847,1285031179043337982554932309686547303929914,305885979526585640750291003,23909790886787887798333,2387032521352044518912463149118,2387032521352242679496432883775,4288379048182855850182652729410,11151712112846314364934975364545932863846324298,36306507388855183972432,2476167837747515523384649160785,297428369414349415783274579,2436557382677474330519436204116,297423794045288006176938069,2476149696628070683185024571479,34979170576848733149275,166173459780896683008791194393155672156,1742394604828461926028754881976698865064030,302267762492004611255801955,2079970197102013431823213238374,275661652363574724636481639,285334093019179959473772648,256318840042486368486103147,85080490189924980418096507144166086764,269618647533855360819271789,34535601934582855080047,2387036154918913922263687665780,74445774203715786664649797383481399414,7871280268180496024175118670146138375515862691435361015954,2505882017350193135371082406036,36749301299813494134934,257528356446190115056556184,33797732162838648166557,3723878398533872664338930374816,67797524626382444011397843746247809186,20609315192253432851066100273518756,188614860271737040517601445,25962752021863400147132925269547174,24015373314535170207209913720805544,11107110622449821144963045813701977586344532137,297422908529501671079778474,383169562539881979214369774700025911154196340841584815,3179184781248305345582339823795,3723878398533602450560311924916,217629079942488143663765687,2476109802076023411421133740216,308312833285020260097530041,270822407382285270320552122,270830672082147016885278907,4169525931606219190899060119742,228514579046818043831130303,253908023169185270478725872963636598979,33797822254624552360137,276871759909884328860096714,299847400960540079474612428,20284826335851861729320266833139917,37634654943364911503566,32616690140372225661136,290177469963009358474123476,11062509097488693951017125307846814380531062998,33945143977044304173271,304682366351142062699190489,34535439789602838386906,18175247753479394130697564646676699,37488324131594596030689,3549205980934084834,221259843537527143557634275,4594082886394812644,216422074223769754784372968,3927605124642085097,37635645810052944599274,2525689065948707416133776316652,31436639006588096059631,37340461887071689808112,2387032527107626828289685723379,228514579046659712009246964,1604558904890050121407663053045,37634745028553745963254,19960278086147424687326398017050875,308303831273890294772242684,276876482798848542256011517,295004614078322860752017662,20041358196073042856597324762585343,459410555597559907776633088,308311652477198167364376836,264782796915679820830972165,454574999820965605759785222,1267801733813949090692437678343,2436495720228649453464509323528,2931588307957733810748174932233,1881896165367509749794790807818,162181069680248262223097648416061004043,1109328479248702872074074790156,1267792054142494204109090363665,10304672454429650288379272804374802,10304553583165017636569135665092883,8600633083084024112648552952437012,1312287004208619690570958978635682527713557,1263270388335738587675477683756637178698006,9087618921352024811390322480584983,19960169089388443691848181800868120,84415876746671973370733302711711668505,84416120135610186781315010644698667290,166172810535768285987940306368754325787,169496691514600756586147933799960254748,83085512698250258351621328679371315485,11463938880508502269018927886364332921744922910,696981374102783355927101626057038639700255,1137445807864647083870656279453923267145172274601892128,305892915610443749014706465,691534197289090749127813928426111381805348,37339633152170874706215,2773168248785530329362929555752,20528215207575680902292424906119468,11107099728096437515142092564748812680227068208,3723878398533908723924691360049,5709671416650406791040807536877792238129649971,226095842306254599969642804,152215024054979782591456440705501501751,2505877188731220968510434711865,10884048715314325628350915348443376911242893626,2268132247813176961412035647803,2505820363018980637599341615420,2971255582984216922732543416637,15172975706336231232647801678469439,10385851610443466499399507460266307,3179184782133857213492353767754,696982703574187846202461666431055875578188,155537363610271070067945943285973784910,1743228743095197694121862142288,461847149182795861154797906,193451598099274489729489235,2268180609716298261414101784916,16552139934422512410727821809162581,20446511152889010671495177655163222,37340497948865331534167,2169066818277832860359635900761,2505874764828293120124231489883,430393531643407235837729117,305894244640800547561445727,19797890041790804217986280237177186,2476177510334213606610425715044,34536502762275232356709,156867889997223168094144632985731602791,296213834703536110908840297,168165922333026845865805284415063857515,475121129304775871720659308,308311653576219420471171438,1399410589795486789484453142734697555499377,37340209683300512242035,1842265156787323341012868405620,285340734711847580704872821,1306833179064121059883355887641496579348856,217632032502421442363267449,2436525943521749829174854392186,276871169560024181851691387,305885389230764286928853373,165508034357877941549259241934612732286,37634727007558166059391,25962752096817538851017276697385344,270826097595949486737201538,2386996251363792715008245799299,163513705120849009428325977458597370244,16771401888260292465008200579203912894803909003,682521274089744609681354678340092832557003278161811852,2047307549851606683903408744211858228287886,299840167746955438483347855,23319278795876943829393,37488252021223999969686,25680461966938727553432,3179155757435102593695609919898,5709649626614249296138148410325377285687843228,37486918810581583501727,270825949751560991858006433,163512407106055497606972960848680130978,308312981777786339131890083,291385954105731089848113574,2971186667866800910915966474665,19960089892662723320120210279307692,165507790493521178977739732640456382893,165508845664166816708965192033545099695,1377587318962081365951398760144853609093557,299847992103141523242326454,483584496656866072398338487,276871759909884336914471352,301050276284162521898817977,2416716485631804297076852038074,1377589313128593596983634842638600050186684,2218658173031107766531266582973,296214573077765996479420864,3842681952546502449131768650177,1388518230497150359338124037827282993125826,2525699947904559663630645041603,227305210955813391914637764,3723878398533368230394339826117,3763492480380958365525756189126,4169535603750789950874880580039,4278471909355921905637561997769,691534196964384000777236258740192720132554,305885979634683029877070283,20284846164652564932834603175614926,305892768649057669907093967,163513705180270131314024237252435712464,1344956105193903735217760835976737556666833,461828554846766162560096723,696978714186270099941170210876477594900949,308312981777777543038867926,110356130984212423707652364366750628136788221794783,224886916450593578097121761,25962752060549764298607201159256546,168167626213910435128985185269029706212,14686178061553964918808936002230758,2416697142818690463012472658407,253902021709162212166834664,218841106616764735526148586,1377607923699807780424134752058422789544429,28383405307592402224914891607077723470019860883248907229779682873672866303]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1082150249495372998173806155124648329683113849412997079418790908523636748044281740293533668458438552469019153025361501551085510434904136697786971871314087429198220274767944560885689710815364467618087208523294432259357807810724668427846385036520785028535168699107563786231565589765957765631830080156581405242219640353867514122563910388136926608663768263342310069250484138075050716314225213071974190999452810461291916464262874674379209132096139213413270018930275742372081207739115626944172533115804777865743488726488887630882312090452215098441912070693700081855038783865737168654778154933647059676449852460523634242740242334959107054659068423816748393483521831071341230119435790019339591968143386642678654919222852333320473041825749873681163928641981113072203645766828443732477408414951247403129272281739189880303410736924025407213063881857093946493202882090101432364919249386932658494680808206697339992756174112508129130102630134182976608812438439739547707506979062560299222950556005305113660033973239821668757089648533756074603702102284488983357014160044413691290360364271259255735930284723515304186930280370342161164937633494844957717743755481212838842712435791125719545047561684669765424540037812871044112275776093596303312495303651057175442923263571984752754391625625535647946698806478976679581620405471091712904071902986993914654762380444043420622712771869025049950764592206356454213308137976759187844137080752041842380271134701907861746171218293491136641472262672094319827789726687677191672514892621891426660039231109236757966980260529404863232605813134602792237103414874845675375177466438644537445766853910507532387775864278829899319704153306797855848837339945374275380956584791858861385910606803549366508437496223803154627457474210751439547972895225611500214356023825870303496116510242965374246022849913865263074694729511838513062756024048372588106801973342397234982128670226876904018236224864879610855643253551678909044513766578317696314083463099032437291767437007303402303917192584830145451767276234883809538073450024397286317495715685976436167349267784988537713126141199496580254811970455766445340873103436594375033179825856645393923838707340017429936722261506750338830485691430685212406889935871499225394599842166516132799207604166873665641813475285478117565110449009875861445886011252978047397813497183800430972471851737658071330031100612399171250385947342055129878845148991436559102525854682785583884372854092158442694363202094913582263891828979654642797013880491955106745664853524188332078410396011747926485183815349132958985703193248105251294932627054471774557401829298906238107440260543900080758897389902843115110051962459779304531974993596060422273618284292615712969483527526117572652423358634911624731329061661767056056613493557436277528659899953124193776924640375653832395689986115388066882352043835492209898951222322669870579530384471508388012521226704120574384159819692371089318034543197713886393526552597621730475199828681559796047243046401574189003289358330485359859322862403068751588898706325247498427949683384772646635425282800191266345700775027868618134183527864364018383382290322256349118361985543225749200468468332090696305907562457876620806769213969001427689908577356997635744776426412555867366121643069377823821464124258652839169546224231530672228849937550701994089562765308038240869230798906404445236734809473528322444639131037796026628775943827114915650341109810136092073336568674080475118881951939862404559057795008887186271685190146021736592671469139105384968004359280203916841882003995624456732891381201946386512507347648891640452931349599311664990475190276472821778240728509860907621133925766409803376573489833473489117315286003546355317389659293367630412581433569869739085064668500939745740041278671064257529079448445165328637921262491898060233694728511139286283980915907552117411012907422901714372069955840582852587089860958301959409476130057811187063404013049098)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307093872184388361979370000,28383405307589589592795180685023677624275503237251170435686679602808101451,36601078573765005449867,15603942085787446111583088452220321406704545246532277140978470733741116283592589056715,217627899927345770741668556,301050571432061099081243341,301049538324314381729176270,3723878398533872686337485445841,1328619227943643237373080599403359978265300,1339498958034477297160166023166208030218965,34683914569881133914839,3783299521305122741461758974681,2436534410725430145571917634266,19148912316906225125729595191335645,295010370147117773816503007,37339579100177643248352,2198841455831238706829390715618,191033303629931729860303588,2218579583702166693220635777765,3723878398533530359980925164262,155538175223607763400414897693747190507,1339503611224640976504080513083081382501101,28042221911050895465199,20528175646692176843000450621774576,3783299521305104727055732284146,2436495720228649482054496197365,284124281611710407660215031,1350402613011954167762217370892359016159994,849412585440368900802466848523251121003259,3971500243473378634818937559804,4040824896299801541337764731645,3921982652528405034947448806142,3971500254099820245943413775103,4011114335356952414740185750272,3852658010328423739553097849601,3892272091585555908349869824770,3931886162216246466022165584643,849415244220879029128342661379044401093380,103688871290144790111308341024348052229,12657332921157891047415158877854470,849415245194553544443146553105021904558855,849412585359288787248594418033022122203912,6958513139126598181903083223097701277492255497,2773165830933891100104580143886,295009779797226828402891538,165508845783010271029999256279255358228,11107110622448441762810362592906628391737498389,6958524029490594052434101684971610074817698586,28383391807870201599435808470680237956005317348443173800427911628070984534,310731276192778006658161631,1875123549787789858569671189394508156239048595732703072477345736838266446553160703]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67629697811939135354787616407876993497534104373115497504237766613869272971008778702734170068834695527869577037208415312234338089578215266976835594100854722974312056670200429661410846005077382338915652446343793250712836861887810500760972317563085003884121826557352645565362645079846734005051500824193532521912143426206226426173775041105840718104826198778075557591237101271840176873733467959699832655117654237101763585441543589155859578786586682089121161787250567954948452314145446130194651068126907520329287871972133883080860259735411394654840521245470894728049362407598170359185545929847183411263088085383606952167501428845685730518972115758730481248560995669818993398393794855356913359015907501353746157645519054140644550770292503323471347430952895883203709744409158338447863167372127532476854349460889610075233446084018289051736413829414406355020740427090675311737436873609337528266058380492216580521797384599227283716955731604077623776363011168452972463569745358905683774072181627641606689827429766252576921017893253832669174485864265362816252751912267002344740189045317359783880788948973622438908523476099747957177675719236900441059566398436174764608402246565610697014594373742752746007097466963409305640558652556610047421449446146713135998419473726312987042300191396663234488427655806452943895457395622615574521540053366437347279932968298259905375196737869366271173091581359549223828554520459727318019215756004637845469161047045059775230544461220290174603843392175061334169583320138655916972530615909346545349732391708817241166604223533459907376838913309831899704276476784183425621569571012054992086563759260634829469201207429330152205260453400835594599006213498422235912674252707164617923002436185642572428206955812010008206367876563200391789678974329359999288758029211633653545248835756855457777551153534328340699572234556901636316868483334957802831952503632013319074538406462703267237347375247130304698700052173020165737328064626420527467305539433583015268617417367147202310914324850998649232575551289488275586443040008908802950410870498257969261263781613686911716813446618684852095244062571127943242926463936073186421928304758213152089413258491790165664901185891231637922552576632779199345895927432768956805135059109806867871064871946451665440861621498230502248310547681414290684248555012400891544134734411743019055008882353871305758237622911713481485841821478781104111661211363885111520428520204690989342367113833125292479115541210312317800405329639004691566133419187888607526760456605563564902331807048204808027783163089719093561586657308201548696870620112309022810938570414367873382086281830115915262454867184085397244796752250195839241539756397035494526657685966212517715428174798204694988228982176364717639266987146482615104965609778369886905250660061544259435093080657784022945512046687181713639462199504183506910419111511157459609514752943333307956435294640553083266305235393010203456177902251088197878709002549227923058918936472625390319861334897026176578330086647264683117777385208426939464)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [56377825827973983312923,290168910709783553533025325,299840317266700586930936879,295005647258153567938288688,212686864880023668691468349528762784818,37634654943360616012851,769333376291930731295465842115558753413410330352950326,227304768017763045266857015,1388477019642038119039463061381837851860026,234619127048220929995541078533482880065,308312980876996044913450050,28558900526089675608296524681813061,191033302783254999914650697,1822468994720084232015351913547,162184315222353895374032518914072779852,1312271049091154754894178213048485594143822,20690444833085301362569550825921618,19148892559434359068941996992371795,156867484299476012066131989736880741460,1388477019642038132337647077142758773627989,2337507670653596743769121791063,31436566948994058132570,165508034338052759654557145047929592924,229721881895335532666100831,32026574493789018430561,11107110601842649133228726528562133847828733029,37635645818847963880550,6958491367701579739319659358440761069414849641,3297028567968914538,257527913670236370182446190,31338430788106637799865831270583525347967152234863884853517441,696967412583883564673603673563082477542530,20690514090019536445891755096972420,304671740017608549830270085,14037061710357084184897353447414921,17282643431280419404746526927559819,124297503803767901444785423395356286094,1034583358044182888875039205315205367995535,849415244707825236393961784258111598369937,1339504276001264583296413718627334721576083,156867727846897155285223456461086923928,36749301304219057396889,15416453767772203485967539201744029,307089591692866605198646430,275657519914511885409754271,301050276284162521898294441,297422908529473087269969066,20121943073167861416947005238058155,31436548934595548847277,86236893438087927687873876138768945955252216929458,30992789678531565876379096182627508,11106990803175119096727528537494828058008984763,3316474990580748632195615454329124682444126781449595420611943339007175,1047160339650679627591563777146815137234564415691924538119872905873902329858017641680195165416,225278967157597736469595361758916787648199865519149622235894776610422298385650,15603905016938375450378520807371567027039146345281078812571698858711427515405671734547,6228816243121226863909629223116287410403103902066188360986,270825949499359412725259632,252571494337902819915676777259990654322,92816594765805310556955144067758663352653658463608,307094610071945784263023994,422945295886142750119573634126926732429566315312468145975846378880,2436487253762586531287033322883,86239034538306042038014654771607038623857062583685,422944692965551213175120085660616865626808870892278337309892287906,2069065681615862216261681366424210197323175,4107749086650342825,760353544321477104085010647301873299338678844739853738,3424327943898555362472888196675013880460103623383583376539268034010541,1355837825961932706207915120785145576955310,4660953671453077214904007900315436243239043775426627063744546996643426447467238491184141918240992309365579192,94535371508058790942324589135758032095136449316026824293575416884196869989007575712361389925071158539548212490440843652027767513568554917375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2043220065309886828209516703045456450163787971164130480774908074837405758576791071293712019168535206471809323657671169409234065907934464812630240404071186203564178714841949871855665554624126643639136948878006379169022428132000919155349993985846421238271100913586626637758539307133567204838772089336095189965555824638799281295796732248932089467300187345122086554450791337469523610197483964099782183390627051745963902602788273528995466390671985746078325808235071967945978075221075861084411837334106997917041663497076965200523809078735287049420878289711341719862626153217873792337691110700009787032107548325833021398284765159800861434535479861177102064403805830282464251710696105835611028382280479258066508492089581049424661015052164899614214565605259699002827901477088489685010761587228798985072182773270589048204607037438116688247405311547884885231860529588080595840725439016400522529344076094125677183479663986388012442910799602922826618516067659159959374541057337446201571153872628985428247334085359882165435674800457426156589487604121101204789966512859778792999745157197124924211740169918226968938450698606489271329243133717634877620608238494182032811088968847082691618255007570357559351011436290433028207838587562475637769606073294625478385463618266664796293588230282082909212426355088555502593687990491542735503001677402484685099474971509440486890637831111822548770820594701221737896775427430661298093107756752666328015754121628183490302414261037192505395209382604462341230738958903802508778859945792138960655788838583016983736772026633326978139318546736108347632752858672968965046558869726917033126892241151742780716827433940524691101152548646305323710024633787134830519120510659773401881427608728871457850620916611870923141066201927565622978090320522714251705114352613694192092314333584124548776314304093779745339978811275664063367291522275310792153234001423279099380967853949215099300697801895702433526293869780909826804723304474790642090628187524964016970051641268427247328429394793915516420329543216081610185786328423338377416160081159888620072701767645790168971054220856885944793697195073796435811140557449956682447275283580522132365509849819749206896976232514346320217752725165895830152111473846953504436709071491985612716999047679741004678374996506199091936362087667645545223679052902269465621899006839961977340587954926323227207860922322573448363711416846818737990530006276812562618674314097448417756141782518432507004250698193170003682570974396034825404909192995514598672161930215260060282222932698806158069797410566109856228794900138256038351941174413654181005910210016872597933633855774215904117585103423874121637591202088693006026599673032518552701001705441760562896415652677992942996237462992985870689011542511523349571248687725054903897042500337195261561911772438607426222808220911217707581807182836967593799983433607252698215097737871995947112304223475048244285592064161341799392897485540430435058897200248491762964748313759642821157149654174121623954178996948995726003909231053849388977983814845704030550154740094774644873490244470172343057646184)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [304685907117057158765911654,6302328130556559029363733172218407551150830380862910897769,1634276720863646549063301471906,33650104057087244508952,210375525024782773476138808,24015472387221949565587707439226700,2436488466673281339729984233344,301050128710209930880229249,3464762924773795538330949563205016702163252935813557150992415109029841,1904776276950869256157707999455945966032860320747698020447091249320904974939332599,28383337879746933050007138821775496824121368040281139866808976153244475391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19949087625059286300059368513282387126706795354525977209694625874253921752888508280615207821754389392727392388092053936235107394520216658503347745253315674351653535214287341211150936821999656304225835591772848733941254415793821240906922563090856777554308054811613381069518782787748063860476266444105278376786865308903952513793388544400978471163205314899961091135479833734587216745781225153206757221309588187637565418917940698290898312384459050002275448238713510851381918472538717390612876326360864462268631507708862072682195411482826534494762440469020622330399133411509061975358944379350999766116444787048322879613004353474381913912247069258848032747738347881858121470322453496092729282017520145079686817037983014207092370508286277231034966992680738835141204425388969387520031339194024422308520243905115703717207724055176327148182178418809279405393854679537489247846600355231655363926851543976964596673333011096165118504505760735740048606747145165399016545761979334906851384539329877298186232592081204392720296765715159727233494026054735034676587398135476865025494833633476895048178666224707942676865667253282784622492859224511968064305732150063481197468554222896436475860889684733120126113313758020919463918245754527192230429320359779660006796435281565895188249470113246639373522362284705480449973703196385772643466663963905642770362237155187071012598406134447026309971867834584161202234288283349318293075720410126684424198854495386412024232274160709082751807939092418961898096031943082330495067098494776010146342796068177292619264129497280835638067708288628610478615507033022279298200353497557670234755188643284684778019746320659028458802132882288118142497963923051353411784058259082897141035664402378365697915487618551680811449295941182559589041755202920668042643010530190379689212875155985672068524028968145353590790158084438224650081088715950786591138044338857985493198335877294176328273479362969659194768723476641592466333758920789656631346017868210661485912171654221242218434237754424740666362550120178095804681043671196979109784283857303603895805168952926100152515341515062791560873463988562869362212779517755413462330797491487015280351291018751579672264982085009770591266277926355287770494522063845206317228205098285739922420090047370109655499485932234925845030487489101112803609287805607376860599970548912659360251579151902566903520188275077045172437985851664406254206849076703884857617133063399754935145803295253465492796841678578878644080075780931100116801289494730961158269861767854581209568021515625311103721207567519360470834017132627252242282202844162691971162615359639668248483985270755280512624990955606263445736387458818533237212558523647340824615398263609453006595763912820435549784050832869702484358998735945853049198507588212317293409721001289054106460709550965094427342341845568244571049320368986789777145078662852824)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [16771543448384361954536723694623727460388478995,10304702164983951516895837552582676,160191122354913103394209757267808362517,287133369458513521128449748148562960408,30831718941419152816609086880489500,22716853391916786698027702912458794,210376115320593132181921836,618741051983561578488425215636539430939935721963177373042169028683,696981373615767788967370575634326090686547,257528356446190115055902808,302259054529800367040471129,297423793973223808626892890,217627899350856430330880094,72450228210301701258760147431847207010,1350403942564537838235371818403174439133300,31338430794094410944875973737767286659651998662396132132266101,769327164374579959639127584499317328021330601156944137,164179212059802700133947445797326823692,2109697680940103650995024863503,31436512846421143691536,18986029086860712861601491963486481,696981374021465522821229679394197735481619,769333375756609400691186921425808648989190396673138964,769333376514938183280772073530915936139893945412755733,769333375979720298516037118134058697596333269269225750,769333376247329240898404595832487316868113607340990743,6302292210865442960214705509469040481013055251259591631128,37339525052583531094297,27747164064665387049242,34831578539479455080731,151133585719689195734475036,461828407164722774384025885,19148862829525880379166502381560094,285340291827831633759871263,20203617472906831012519182473240864,425564321925098646422987041,1257880076069948437562737533218,160191284693422927431077164956466946339,154207811066227980487726107126255198500,1257893373811242338514801828133,1881891329073755308344841183526,10385802025136883935279261779665191,10304672454427731124352693495111976,1399406600569848070265815528536964422574377,1355841817540865734381934938523191705739562,20203696703488673520364641367892267,9817716331555491848114816317956396,84416120105873029470470410794578518317,84415795567515961472821514555293180206,57004139701048007343242416717052911707313118847281,658855790409771905004532527396740156858674,13471207395533743128375532759613113785960145203,33797804233626825138485,2466261898843615266239899640119,165506167970094456809701021045717082425,1350402613011954144788198372654420740841786,466979008735815253851798642733446303126499634337489212,2466237717670549623838492696894,81853548186593037870064481060550849173017295069503,295005499630151183516180800,1372184677047283867656652486919145144262977,2545513032424336043826134098242,11463971548945603791223351654129248857957998917,11463971544292980752620299376669327671000047944,3723985993964926137242087629134,2047307551474239027591173102341378832376146,137392484038066351013361660663056361257743300829525,28383405299363071142466810515981733881586792645685009321026084068731527521,28383405287841123713209661448608529595976131741288597413792607618326208878,20852783340498275064686309718925680,127827493477827050515595871243998980285520598901456472283844200666514031987833498170696058,76734430544409790058003468433990717315016251138179983305023886,310731423892980938812858767,3464771154908273439775740970408972795987624050430196350680746634650031,3464762925778131815992453020806423508255036446126910570163664961020342,3464771149885390413313333433352095532889966180288915551631786575274440,760348063868808405012292181044933796267517093274984917,8578357879244182971081035019908351779081311821903147721626733021492111652015716022803315850879487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63584500471600568289395829896172832171208013569552758812890579711658225804164615688738269450092883953910135492713628089844905919557026603803322503271747763834454241509929385854873659304764668495300496153916962717290375460184544187282037199447180988449739588229522500841933410565149068032630504299701907403614877178342322038345567291830457742029422788306964453654168688954447520053597558956578967716961119437225917911459580994643484963822837426802045162709688830271756497964513961318123202167834833541714920053003677935597568575758939648287824563349991019715957614308656954367697096754316189594502382168932193350404019813873890117332564832887555633949999847094331303228874806804222327060871660073388043126796645051409025047945291781232853626649596473647928361631018662629241767265912185866929543089317716925513682493395803887042981766478557408201837337497679987952873978401815545458183699055240620739027034004870934942534817856438368532417343006041086967304396725757293278485066575066262898452752119431593110115202608139528066917422498375919348081912291687493203529291077574330555248786391467727627179796228322876487590633821205027614182631988668621454288922417396303525651748957447579071656309744567521494666791027364137185915783784546199121056600646231547699227566260759947069740075431017069818933350902407369635837720298159515400592651422419409917107707676792342988142360368215174162175196795856556591944794848914360636329072054739590182481535075266048008008949723427955068970606272818770970919448134086204766328102571631817647902055159174799329209001293319343898398115414240481886550911675323578233072391193953893542314830281626789048291693289320589596315696581021086119973707835994624933274150510968489643623935595017847517318659155663839401487890579103564163115457171317130882416099373831839679697448275348716108525441004056231069427226354950824931308305807413671266264208089267002737973917305273614710985309638057609886691698272851563026466844594371442454191449788382743435830038495524834171322971838397375161218219849846001853482957003070142139054036224388097922113904018793598735592003561694300109714628926780922081626435734198277309379429487299241410677238470359374373138702656426639295174367765388440457753598164711476848192347353056932328191665205645566651668827746218043936419098256191737676130978121095347414886617494658674657598618520497248100786942917583950402859346587358543362671553969590452008333429271401354894787957381450937863209931869569849191296841326773373915420916445172468005478024078365638432988242521033693785863649476081526860473735655173834497716029771739339296072242944469511396874287611149566492403112811176195429316638709713027876878838835543047444155115739522018351918354993212767380396400195421679099380071313752109183578205849000522604079795132188825989749214260855726864867773498742182889490623537555739281310923281584551210074596916917400349814947357659046991045580365155184368115032671170065835856009991923805472969451269024053377668838421514551610090113337575495852921228211875464064755561760750771036355506592178180032748042857134379970119937108228480931983910047972845141164037055040760749138140996042271477027399434052)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [301058835699517911549026869,2476177510334555939558418129463,33060384707480843723320,270821816563995774673003066,19554233678300153738653375117042574,155536227834967902260212982032114787216,3109852884902137712962876285919,769333375756680179423506476626209030907536204461122530,93911471977828523793493732131549073558883862979556,6302379014197564342085051399507670442140325777796550763498,1285060426521840917223159052494453521687536,706470171562447216413640861775101876545089741851075572,286547594045645034651263989,20852783346543937684947298684773366,276871759909884330202276855,304684285605361614123312120,1355809912093139185866904084570777188180989,11107110618461406951252109598850822781033915390,276875449258699078823486463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 103565118741109997961969606077387305276960481478980041985637106914556548741756424542759465025232699426837075320977021112912381168792153567819470961964794671958464119473998583565924502624546973303535423728679499441469413164693661001002787987585119890446373641450686124890678759535079646550887618071026705769349288935765808062236749428279083862704334763580974048033032398009418151221971104009900450838670705522898601438660407165490860345532054726903362915465104431503151211474990675416810157834586122247068616767559596132251910736405251313620014777280319454343844096112861299262432104805115463872130954497082130938022062897112058720057019698891662866871754045269723314562816659913981783053211131383467022350922115197427532202267666643398708932896802214287032506363370567237667900053620812915017624254973904745149191373305853193318494120428029509316605232094230875572906266188427335137782152480555657612060509585630764234380842030477874863779764694487735878874101653790366681188220702817730645118198197163821539482906652833407996062904935885354958941415878957527374940875517569810776696909399379509683392549979453436802985887494073381716867395448696023482218360320874046505614725912283797794654545390976383596221531816627785752400347710171499875336838784493475283304631825953825620470375992658964704257758873417830047681826346187830315113005786531773611413282834219813271462059409017515580342906266207994805159359955407346068395049897449400019455027879635221689580513643849332728591606784526495395642631717662843695977774315018508178642794467760112030718232366486907596955716729858590663882815847089486854034413639777834737714660604281112902020466174909430622083731122455341431598310181493208553627378508827886022022490701811352091454545571836115520852217389310963462098541912954511302262647118090186018022111689169243322669354829803208116599130096452080912754237233295193475000749912833578025779174175301219831141229373942213822801433043197609954526485876093704958248690893802199985267078603807920263045734106407470918183672656469426938862386953575357442311476422839103846427853640255530902608139002998698544741828499129556258716391356358388190009589624135484238069314309555604672359782694484798412871036418123513312236792282508880406806184611730704070170533768444707756876832961263131845715190124928926663948313363360083929605751755079647398386349348924940898212688212336125269637705703257281262395469388427623696345876195406469374318212083531533669207564366422610518511254960221757921548359341752397486739285998872113475176467405879569360395326715229124615361022122087331708544988832340775070767329084828275444083818394449241105144677216546969297380985223712173876407153018162296359099023753591214915861710199386512420522592346818718060452769284151520787969506045111895870505977446370757571215633349286208880542468941633619725618412981115011284957478450456518255302087031619467080900725811662357154906836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [259947093583189105867465728,24339961226686310358480019850044419,251482546468226288100484101,30911660040108546434440618560201737,90989450219106941139921713006497798185614450762768,24339485793635942417332289520444433,301049538378357577257624594,253238054892457225194117360796109251626,2476109802076023393826263344174,301050276302181319259104307,2386991415660262021921964729396,165507384894864844945265952432606913592,2545513033014703918377827083321,10883765568480735634637458069083190346751288379,167502525002367305317672434099403531327,20527650699663621501297363111519296,24339961177118580614634365438305345,92815345869614391166570532296610657326187554939979,37634672962157171811405,222469359995293901565764691,2436545286334863663238428173397,93911471977828522657649030566440497760653657646170,28383135660396857387261519597234930422956406995317292178953274599842653276,20690494353107233696643382552437855,1904750941136173959796106094053301066545137925688665147023001824216234315985331297,1388477019642008408478520212255240272880741,25475964284228668315058909844972646,304675872952972190299071591,2416744297419774144186211935336,2139382854588404916955612619881,618741051983561578488737469633438086093327823807750568452659815531,3723878398533872699523302990956,304676758108448551817061487,11374741344233143026665970424520516869722547314,152215024054942305891048387201085613171,84416119897888222538150001747999335542,20528274684314352480884928457843832,301049243176385011509765242,6302385010010440304741216033553454000556257340604761449599,20122408518064989369167820253701248,20852803126980523401078909984089219,1350403942564537838235371818387785034736772,297423793991242609478182021,2525699947904433569438148830342,31583672463447324009607,1361292982525135343816984098966796717663370,696981373615817341632513648589788972852363,207956492793932798521287820,1361292982525184873510027553890273642751117,696981374102634783779574266598782995014799,736385646435851453441022134830014390995975022058185873,114733454310287781233566183637665365503833002550425,270826835195344703128052910,31731822944967077963062,379619974628471217819821372,6302385000508270849463404524059972504354123503790493410711,422945898585923194533348555169110719518465281636555667169392600497,422945897997444906840847233559505461092746555126959844250889364959,51227280879324157705025302734867741453951447780520343513212384,422945898267164122033243672630574537871200971443857929755203347960,6179764406614455713856568972239547781895862930867789899262,212686864880023668839096338712602650111]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8917401119127925511943250793975896153939901234517482916880064092383454315675606637419215646016617198358738428429804162557240237076162732369372899485573873642904014362559989158460412029547245601945884168527637526589486751206472455098933024912638958389311001382978408537018772593881280040326309636455261051518378972547126262210752148644051727505897314135897920857309761271180678558594182446243076869509865259691741484816224604745268500982828381859700158973871588660043106384632942491297077703599094332968293104906753367882556402560353053309767611631577880528904972136431186843491813293073217323087082459302025599566958976820212562672920934710771637450506129273739517144666145141969338008695097787443963794496527797693012818850364771229207317754553391271236635329901175052535840092794970583786739800998199951400046296591790106440581857005339466523332254143462140240056831478566916647555053165826661485950614780400325011431585051135681920113459272982575138676616723189262373994561261936061234706739253186388896441301835582132518302705123922797844924298657068012152110304669333086536833045061037074369745410301973790156583775015726834325784690580453638765626521312451367891520081979079442463670942296764656064637638319737796619581729376396876109952617425896555422068759118124193446033251571273216910928105232164540294465961812550198537086148871507653227146157506433246951038615929171832941466645816450370127732412976071034754867159920774338022933404776115956776958154798458901423900369905098811389723878360942635720377100136808692000129008649285522336167298877603724321211063255758650322658175188097832699214430669636416254144510938586511262345143021368755778828097827706207930404381779813783405433109347799043310092463534399553616975116584008291386850551331318530209094765320369581790406121486114137624613701925647119030647495286746688375304312397933743437490540092743525864025494593428012537616322044601829207681540913528705999847277910531169178059582274149681971395156907856497546478333643978887245351606062061290757051870694489739006558752770890981204931155128005547404730228277561411385915619670630398693558694745392596564136124671164933030024976539962749060187311222759988053578274331521919002822689994452960581962670691515200750628621631805016599906270373969868800875259595522047550178847554051321570478901504311142628739277420952790250637665744817897594021603544145088571644188907212368531147638492091375890637522621435986648070503824059430110512107479104051086583695030373540238911543158109931791201325405060034056326867269231318823602585903441305698379438819453114303825109174533327164226813797963961753263159661238402815157899070870885153452671135008766450900440036378867448001397535946987955337201961271303691749792752651114243778451168579400313257841312341762677403583336552684936399707521220011708242087795354060465816614242766201125328659509355445987006336106758138766132618012703755970200249065141890444441841693968503608820999569645431197267600422131980549311830949859332165692773345545766831566912476835484772940278165815745259724944824748281644768022293651597550178429798002857606854057941213981148652274035753470417934)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [419654286280940115933173631731898747582434223721605469794108057194,5709557067813683773750473736338643430239381101,169491742517500391765453805984781575838,9817686620994548962959421720012469,1372183346196477345108314239945488423233209,1372183346196477345108314239945487617926842,85080734143383199721626390246577940156,2047347418577496177410013833326671870895806,466979008735815251192287916342996026434888990766966490,20122408600271945661452939466942181,6302385006721080104814438437883665557250364106389477795561,19797969280834093634738913020618474,20528175646692177869917930201687787,769334106507357281428638247565914612347915465965577964,19229834001948184766542715505780463,2387034944959824495105736058612,3464772798805598438664273654230189234949958876020208457351975387670482,127827554252946083147371756339505628697374022046339286054377528529710860557887384932526045,1047163323893706807825013661226645526842012150184417823976214755986342494815828965228266006527]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 346209812924172619714959071274614410634587177054099551996762359261571945624357253258062579955263480957499384690836277784352573700468318636422904730371530311230987657336554792206417693027597756268635786555744871906950033052449099035665277144900363574620301420577970914232570467231360881786466414287220692551439130946029291951267262809811871598846311767236358582533016671324004986448494047431070262821424275611683452827386660347221045563438696594583195037983344646165144058400574642514608491529290996282839676427371322699817045778521171886271079468123876176423892988719298697544683020552360547000392178747196377323342392515781480974119055331767284938641563602385558588768665862193835858652938119180043543397569574223905234468619902197659812828348502021199160460417775080481521472139731629983772928075093300508218446987756969729166921445281760618644876627105800212124100267089408331618380038677795617071602603934405172329864159104441558535296603008803500155116408010502220859272012190109639922594874275413116025648553313873663428130299406738768582220292231872652723007219153421369470533926883876746162803906224082503376381502672162723163621429866081170315801364063797623249407722941158338218222253294869559852052136671538274485044776708376201435483789788153677594442423245568218342539082029429364296678328736324270909697199776003162235291792920536985004495985494161764592982087035262993922134738480918433499843710601820342472206295728203748110408485114060492166201889670668942723529070551716407505045140853416556975130089237480413424238244543862921700124171842634120797053578180328354896262800467467254857164308134725200611518002091198999896724734114973997749618606704273934233437034972690760490252318096853532614504227671938773409361147275880215475118745709075956024103905658858061737822367199464551961063859934501454874198467574393067518444633587898346650488386782539758667628162782621699905162640071794843729072906084691090627402167539430414757356152130163642401345544865550688122663159922324715961512795203977213450164019807111892367863998244991542225292871123724892073092913956895956254666531801900848057785690612120409596086826474765068868090098877170196763658830199977361999767734244066664183539192980367696893817153482957376519513954177916230561587816754587580263231168431269664175671823593583372316099191039144249919801578051664400995736371142557409268257070180058359900073863996154617754809309482173446828493876285075072064879617675469941829585120138561195416099669008436783513943412678949343558965107245174109828800944277059226743917564703069026699042838273631123779564020327631504704329454393267301478287148612122301640602757348177809927273102574975790993262048944272751075858111238966953072651343826129535192271917008700551856082007000942984800141471003514925091258337652405310105962890154814325361382066297591012258648437642890333)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51629137975060916522983240666920293273885660793423345249822771,92085665541178270853145511465080985011710386808921,51629137975060916523108467901341944328875834428271823304927605,32026880723170248698230,20284846164659796975281009971014007,31140950614475461437816,163512407106055497607063043837954632058,10973240797101630572086985925557503430237104507,2525699947904613733223043639689,92085665541178271583391504706296851950059371407764,93912854939854745394214607381340850404176841025944,422945898291699028156278707543412259582950036392185098682091055574,419653884963414518991961258333149895473296426320820408641727113690,769334107756503947422177657397041682120933947449682396,4716004357744638699551711677719168814668512115598603594876294158241985426109807785167272005297416428885780988,3437804625620291745570283765728069399360641190801541443233012807248383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 460775898993891610855089423441150349484612539347004001216409837185122393398153616659656513583444661014956387577343843856364701405949229187394828104899310795979304096876609652666509750971225742766096330276961758081854880393524986779619924478499182943744516836824746130164519560241960624787969304670232064480191294550248614912091189856967272133811245833907307129735072968475883163361418117642529790200450852823039738438937260788135132662087479622974627818693831869435523615599785366213004931521062930605992045274443727509920356476948477929684602004349220674306854914009232334583558012152772065180622429057884860921775364186640783848066738333314734429800310923774960731001742030747710089067687460398300227142416385020245829421820804162911465353372743915110554638297096136530218837155729544234757267309040616822693817845250857987223091493893801707611761276911982819209040692832600034760151303184216297638252187274967422910128699689538561842794637700114097330626590656598378376934802842649510209809917149452450091833062307635292729663661167826298261338267548081593059502505232444232942290150370936062630368167189613909446733391420093251306637681828042220846795114989974009267935325000383711083192645614918225097728858256158136689073570830450712086379937481332190921434747961365854167892919285696902465728416307824110257304288310639294937088644995250296183875824965103951975265535090952114738777975443075513172741805594123457645352874926487591587457369891615396320138515802535470883375196456904941703537238441393582725342351134025600043743003833037109192645209386237625607598609287965093776480027006626127737117930417304803998912858180780474272496768898636569575371425006365943242242531609107962803809361324404304437903406161851646049903171939122184810557890237146247693057049603724909290552811253492063138002890129628341768962345757802553669031345946765611599418900054945902834665558578372642340815206944459846695179056186739858361718339481360185181664988336304116659586661617643755795954291215543049931927950006621469161677988204125736986923116725088782433464143530097192926606995884603622953651158314369259512735310818241342739866626060770180172749405570169251074808242096787704123589275551644218427574324912489571510743182191627466472894471721619653501104513955698024219189024865135794103191975263314714689258243722475569801484402674195114478650073775215472909390417418939933488544980519589334566122015594253255526282015435628310251213505187609452813326755627593508937559698626577757609286540060300801819971910729458017206648976850528187870898373590926321942838354360705240430239521891321631814668352940769569488156512080881323332289048931903891211533940855731442259429521114123107244521607227088422476794666218702791336622735567785491424508435569902190957309758849447979714991467341902774194283044293795842565820755159933056460084118744993000)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [34535710009978527066661,25385314061759374731888,6302385006721303286496977620473664979263311239168698231426,2476177509301538271429878000260,163514598081719703038884139146092096133,6302385006721080104817097056134512218209535112088048774059,20447125229186972518007435821362102,50624630018985622590793364826525887419950791309435285099391930,51629137975064204901667235198486320889401472411512965449001933,2069065681615862216261681366424210197326835,680631867726080869210926761216704152120308,8578361954808469651582858190189217663831718400876509603946755898143530431108347571047567203380223]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 660371618210971217370129992457864451593911173952932799504377941863413933519745916217195419437700235637995359635382263471612214570941791801407159217937116330243458174623736693692938823103501979947533321386286369216288325374184790798571014918589507069517997380805327809754795391919001365276437806642224039495637064760460757363703191809645892562201785222078059662777725883091760627773193339172362269072720265981871500223660653853251766763455489425726397741635766866944003165906091401246296210931057509396899087350287673307308332176600493454664245553269938562178602480002833385230865129076641835968359845425493916249871121189246846323618855685668320318220270541282206679363080699771587425558416815167243129964170011967512088340896322295072689138063517091240429496087375406553060281431229078806296455976863436676211973416995536243858954521684871935244298124213373492931229500772926890731539892398980522381429183815695584452936168353231663211261350539456806243857083568466107052513929772811811624279798036337188349125172950602564217221066010006825373219041553544066371177366978529935301237187941911732244064491490819344860219474633322764061283530435673423876024987829641453795749104405152016301898083259509076943667744161313441645263077709300883676438665970201701739804801912553645993171679381596703314770851361460375047304399088725900581365638311480492361206035000942176715601509668721954381387738876040578740593793962353274991678017838370406465888994608298161322493275857275355668190822290397456686309054712174679532851737938036187193982705567682743996260366191645897838578886825304136543415176374809425521504772309013598754830125229615903642541947505845717892717492381795669951829407333887093410974436878507418188552939820704417300133255063482951479003290777908657528813897585299977822422502987004415456804176093757725385649190491412528926319476525476376417963329571997786655451689704151246954961357090421167352569937148121204865139309335674597359228083579984038585352406211898005906533984468201173217476308961458527911345141394949629607373638730547693682821835501189657750581637400116482513101125879947375454817316797706122286323736959992664393580753823939067987261996002972550295217435453438564894600113778981661212430362049995616600806468056445595978476781165471696968376349545063313406845112975068688656672638857689366577264832922629632261760151243012242235242387682382867335658598426507021644029755287108993625616186543183523145674988548985840388383337178657724787567837381747313934480096082434947530953728449478795596143716896066383167776211913199818012477189067284088890250050291118698261697594924809972603739318400691351765645470892098871257561501847603976663386050756719036463928568361917602459510156010721176046970592271793210850581108025039439759986566525649414631498075392122145144758287257852313)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302385006721704699910551171690212622192218909675805879326,6302385006721080273600474443507234206666591036645347044383,19797890041791246993900453969013792,6958513141121170530517256965179749635141282850,19960278077684647973476274214415395,160190554298874467044697229641743477797,279289906697023172663290922,3723878399419406447471489756203,3464762926782958638907723951439551553611042491368889605116591378148403,20527680413851341809261250339548224,10304702164988673973479291074096196,168832158963307725215799782696006069318,85080734143383199721572292067951684679,93912810332915841398596389485480979141724111514698,2525623776427347999349089086541,769333375979720298516036949721013682511595711700544590,721437044320741678325454088474777401193558152829611089,276871021986040802896424020,85080734083956028926662957472991423573,37634745028553745443926,46773449806549502104435078530350984275945426693207,93911471977828522657649030566440407671068924193880,32026394321216353250393,2842427609877344791826313260122,276870726549887625942936667,228514579497248373164878940,218839925862963826614217821,19148456740462296870959048230317150,304677644146900954252749919,304677644146914148392283232,19148456740461411283093137723894882,275659882268902548737272931,34535439787401395219556,19148337890964084968898972359732325,291377245927299041492610150,218839925989115193715469415,291386101679529702525381736,291377246161510411371687017,291377246269596802428578922,284125167019377330106543211,286543313698425376751889516,291386101247184138297814125,291386101787616093582273646,305886127100489819698900079,20689919883639188628719061265427568,228513103577578491305929841,228513103469492100249037938,228512217863613990256389235,228512218025776562190560372,228511332419898452197911669,226094956790444053603691638,226094366350518506822184055,211587256515142956725709944,769333376514938183280771905117870921055156387844074617,247852817170000828301192314,188613828623330326076075131,204332816027588276517743740,276868365330617394101365885,166172485690399667443894345171471871103,19148446842987497111691134459849856,484802275814621415383116930,20446461617153553421369559655263364,2268127411224184533964024589446,34535601934582582520967,116985045916353089963943431456661843080,2268132247812780589637029473417,18174831741544566333825894860074122,18580549281233080221685624165248139,217625095445777018493774988,19878623499493859681524119596051597,2505813108578240876911889624206,15091905481789512429302349780888719,20203132144795973500742996767681680,19797483953931865911878680916667537,34978161645170424458386,165507384894864844945265943636241460372,290158726161244713024531605,6302376030178425233275431287563285613661312064160348908695,20447125229186971148844974011100312,21251820216580740263065,10973240797101630572086985925539460442811182234,1355848463355920025909220346241205811981467,15173064850109793715684366141500572,3169277630613869799247730158750,275668146175924032565718176,20852832871399801743476239965891745,696969406425897053925368457537443566365867,3109777922941762106782305299630,295009336624980509334482097,12657233855728945638843095019826354,12657273474646496237167986518142131,473921944663196409300659380,484802277039728071873014966,493264757849096867300650167,484802277111794463077706936,489637980390252979776531641,470295167276418912981232826,475130870554877429680057531,1173454295151523350100478523366777042496066814380747965,12657273474646496345280767196277950,12657273489155673152846862868163775,849429203630190267994006546706588156898497,103690088234701664036984491982849977539,103688871290144790111236274634217106628,939907785061294118530882135448739313429051478240996550,2416734624242149630103517408456,51629064364377793236138996030179883154861583100735211623558348,34535439787402737396941,6302385000508270871242805721803413330138214507986836925766,152215023827184312238058231641702214983,9817686620994548998988218738978165,6302364048420798095418570353777651509504844720537900822012,30830530399284500837718460707810813,1693697842749344786864759778814,1742394604828461926028754881976698865069567]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 21617191705827688468911401347800953347631622671905612262236530231679947462144729158332304122075054438864431688845447389570870743018691345161522903566952327066996718952163613250427801870032693183713195863272560080272686595263389301101009778260837137922982547522305104754505137627146969646508084591364416139509642294627971744826591969294152836512287434358236109006933461529140285957821598559673982228698344133137593518598322996550824418392210309303533996064190206368034282397576500097653133210610774767512458826586160507584147203336049939325970707925078724596214624388366349470993546084173605536134260583150985394136290302100256217089074179817984987753644662896235145005451029475153368704629318374474604258515749901448644782653644363730956061519603375232032558029368998971123239137221094008720648030752701634050324894502938273842090209097159936828174701154084443090420850506650802029550251129610005042926544034444163368708526148857615958297347795778506280636752633394943260556142342868874361315792364353903791592513185774195966906142264772594009485039460187181513154880030380592140992801524711319634793554273658441451449480896118204112733610469446902578460954396432890858284304998401100513630747175749398054843863729601603628265594956428683317716831960048357829394182124469620778450456497096913159813949892293901371610771847593506729898123573249960429931192414197409526726847672529495960014338735311286333186614264262346044099297820379888991686256375751508043276358582686151091297496311383853321338359340097757559147118412588014464144129481746826854640937318766045280553621918952679512529299697389925449014458147270033087117161232346526372526104500704342803415274802370184913857001830577145034368852319671784623663407322764844008417314108204777682529682688133297752760406871474315968728913054015458792919871670464610726016050506658382932290923764763077551962970434082925147048608102240923242311258900784710721088988037319408715840855663264352308343126563223169650146627959140860373168891788309311223390474472828137430796116571876295836822279551450794969250611539002275607707489647379748407733285595546905894972554174514319159654568552171231025109101820289531474257464911395055561513034149185246331574741174532670559816762816301804918406418282606624064009719888854496092895663038158300174522259980806351527490936324892343186075814283759226701053667658271104979803765138691851801346329352382899250174703938575683844519840238599769938390008488801855325674020542228439103989102512359381691980924326687717617763817974701900918262615705306293213605456542698621477247684743925853606544761405241308049623940032656667091097754413158119206974243342165283653733739852822807267844200692031302022538467063403849000393804537047442312918480060334800913286682792905286950406399205802878575290158220322038136676474149431517132932013893699153250899509193566913458898043288156583056537684260257219463663640281531948372533528500413812449468501788917528124233365419553687836163056502928973591064948224036211535913816198370282713399502428644828907715209524524773936997315371266907780387285203274971092577539657013043752218130228274137770278513833880135310700122603060386177513803612563099098133884527854691275906134510020608035576594508628003076853642947610206621657568426796064147146712709688437481540392131206116308787850987574225850640936620)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769322778442393051635708454416772993207748267560808101,12657273481902561029092044146880166,424355986058996613137706667,3109834742898240070094595468973,10385792149422749001145461331373746,748378731548155945006366071413098207939578939913449143,3825489044946542233333569660144767758420207616052236693195,103688871270337749187594351446072372941,295012731564574978445979342,4576211425201860305,2436557382677474330521583988436,270822703088575216857525973,154205377107742435687897043001334968025,19554560545250426963205228094959333,7258365859452879346625783512471655690180967241662000410435,3783299521305050683868794793796,2317687322395056865618732920709,304672329250560600919912326,19797889998264751588655474400472975,36749175161640532422545,2436561008569273250905637695379,6302367047788960582679379064038440139175691753884167843771,85080734083975371739830841334800854972,278084522940441689919991741,278084522940441686161895358,278084522940457085498699711,278084522940441690993733568,36749337333016076431297,37487819466751489388482,304675871025422751275331523,2387027691404276312178948976580,31879811257309774589893,302267762221753456221335494,308303683645916501410688967,2337507670063300966395765469128,3486192698523052831414101716937,14317927846660290247133925137586954674996326350,20203538195173783657722684865163215,165507384894864844945265943631678058448,85079273245348761317871070309357367249,1339506933239945138193621799231560516808658,466978643360411378937680118171903883548545946309504980,9367079724781137725978675049189222456799424175062115037143,1388504933511168397758999647921365987504092,301058836456188620181385181,9367750259541386158687954702338563943871333206248930553836,85080409377202842645930999019253575661,13381971624003563297959823989270695592199368690,5174360963117194438887455758878790776087785462,2608848256035654068973637955407230671448636509477121226274584817929033447168159743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 145041837459151983120262542478632505080786543572222051429056284634840230451682813958791192203105565393858050048859837541515652546494713255422098378596214519367560055155525833887917932291755003420317133959174166168776340090402964949061834151052357321528755424630200253395998068817567504805619568548801503156618536908770810883570387840669755213436812614978578533868833225021686807182138651514766549762498078234167765612182284624087761077633325409132431321830875219767024379813764611259018450012667378649204188565139708769513170138554610403765665950744657183853996554177653481148732595378014302655673255501679694048252870695378538281480199140863379596008179682812931503696675032287696242479498769188578171895823557579766814637881454405737257113367446179952789302360299706521586473001461929126084822757242299218813698658822602630178449595692041869225695503407609497344042762478220262852829820703389592404522591360370145726899546461559376580513302807657012410305301307788465471990696807683496590691414452324018918425501637097389806540240036589071207390323346476197622372999508478893044678154173042595943490190967938669365716411460452998583334718496866873923604509627371396400728020435089626129745648198148789913460974310031144534873871732695112749194153588237536798187991154464337498426350398186367890185463959600047586055930620299289043542163197752097134014304791386076403483700235858990561218882133078846493254958825584493716685110592062465368794772505843703828026225068391368212924820067011764938263973343728826020766997980589788191952376649733093406177263561866676987518746446105982961118470854255981506313188991651819586974401586944187292785527016197777405044038779876988461349888818844667547951365827429595540213442011198533847632280642944490727231322625882347660066816675119999950978793231815855432485098430515754040908376532999141045755871442851580536092579458398860972981031633769832979454924729719868709398110569792446657025296680878027416222412135018468952814020766192371652918295190020011360911556473855802079492675004803805190454066706295992865097586245068951861623902352696773222544613386568703907980873707565384597393767608038944178226497002642126876864972490300253529939242546678204018860501598841091136700255658152839288808582681721984236503972531813245555902243686605378975921197793916317360982506272432923957053697275695566059860549051312996960749456179963704427609815545105877631501611831168894072743000375073813416412852211906687312020997076150574067844687785780725696449723736487536280573778235701292687523553841799978267774810906781241894261092977094548652119502567215174558494408949223843576992171076555678538412410468469415556925572959766476481294485996576717456506996331677028602694507801492502163609124476274379285657744379741825959375779580635002968081669376291771531299623005742156479817787869219713043832089863089926243499051362459767525748864279284176955584196447795493308223535336646591541813429388970042872382898341390028985466151752715423468647956849954529430479632776601997499470184)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [57004228855036116808390937762504352682828681326605,2990994923619346664105025155090,3783299521305122719464814522390,1524632498217169290331974388503337180475416,156867484329234935945228256629308141596,33945864616753132089375,276870726549887653323354151,36454369571815103017004,2831225165319041770042676959419202905653900983544463376598371647002517126962360458,12657114950614833408278631129690273,24339961197672090489566136931365030,2931576218994883743416842465448,93912497986338210402956152335332298478239775338669,6958442361723831200473261129844221413451247792,34536232493501968691377,218839925862992413916541108,2080055731869835063316160683557780145877176,24339654167988837840328397263384763,28383000808003156778158337913727837413870026368255648119396884445326618838,3109849254287756101743765598426,301056475002731200464695516,297428516934256602317959390,696982703574227463913447700413956364218597,36749301304219056877823,301056917940763950630973697,2223440626899090113992889585226094643003216309965360349337867255117614379835142410,20528155833606477321803828464333067,5709557067813683793562351248828859055162470669,4817527259872215459177427962882503084426277138,1792736673555257954053372391700,301056475002605855333822741,19797483953931865767741502608257304,270832296386490006026203417,32470161148235592413469,17525953113524102995263365086458142,103688871270330494156684865826114646303,297423793991242603572080929,257525109368818199826411812,2466202654098441444616005628204,20203548128916948229155846506819886,103688384304304101750303217174165958961,152214456147500003997309198988722712894,696981374102783336584288458179772557340993,2416734624242149627904492613955,769331914254901285073773976037665148996565575844901190,265995560126506518563172679,256315298033360053704995145,2268133457181772439619415978317,16876945707096785960011804034150734,25962128094038380723412692422668623,3763492480381408793662777602388,257527913382010391804916053,1219687656266128356013880578235401487003992,310731571484798371939365209,18661797760679728178846231757205851,422945295371158381065639650918227271549160417834952712607811645811,422945295886091860265759131398095421207066779689950586678715232633,19797969284462788654158547717599610,1143524201604173115074213220500312833639476331220447612,90989450175546810246536577556948078801479699149186,103688384334014662693152343771744940419,14317927845331143470183183605634862644076622239,132938216032259356837265275783794799010,1792733045892301342635363021219,11240621053782447811093171328805146005700260260,310728323560804706375578022,310728324137265458679001511,310729210013326560965046696,310729209580980996737479081,310729210085384155002974634,19311191453972049745166629358940587,214002894220727439735009708,286549216494302620199825837,214005698323985027191157166,301056917940636395470991791,308311358410126099634598320,301056917976665192489955761,308311358338068505596670386,281713809678897149322867123,93912765595280592770404087003336448111808980332980,310731571556855965977293237,305893211514905270875468214,310731276336893192586539447,288967363623807404859077048,301056917436233237205496249,310729209004520244434055611,214005698324057613212201404,1399410589633207689896656484250169757282749,310731571484798371939365310,310731571484798371939365311,310731571556855965977293248,1399406601624681979284800206618022093140417,2287990063621260684822225760706,769334106730538963967820837565336625295048245186015683,310731571484798371939365316,769334106507357284087256498412575571518921164536558021,769334107131952377541372054112979554202718752293663174,709461496648391012333756093841078500122197560247857607,163513867845643277961123532398377447880,310731571484798371939365321,286547593180824133759283658,18986494609135293014541375533625803,121639047822096752981708722258123305420,19797919763229569857682621669978573,162184964348595311135956495292905173454,10527215014066758554404194124471516428631945679,286549217611292103064564176,301056917670420417828762065,7850777095235960220306713830456217084468539858,154205377038402077009178565509005586899,281713514260775992327811541,162184396411415850308185272351963623894,1173458680905277073926948030347275414613434026513281495,422945295861556954142724118263993228634692087224604349352234594782,769322778442371272233212636761313502317715430377927135,1904776276840212082651951849059686506930148561440574298289568696862246812708024831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59434021258276887096006178738322560129258063477209014295156283652879284492677136035804738087262325388652994814836887729613767282844471409232397587570367490222200032565062686256696095709924975036246068837697044791520250828640218426209938568282620742957931515589935272063044188568161286880543787055908465161977971824489638429689351997859232236636831963664692200749868834512824080325561847729714451115141731800253825801239665166213480054130157686017498501571759686275752247610959179214506776644435128990399345979787315219414528967646793307624496136399294789832093483229817048122731423384948232117850054084369745317062261774219685136632525415144620545723388573135398824053174729803076603846970419942707532667719295293181238385200254312495167985099715091201871577060097372237869979193081043384436592888768534347599065284557803752064815443059026637484525292380455588445468234566346519532870973846260441330531848671028165491895831750277009653033486249056819230857620795936114446870115763001810511002401594049041891534630087813307174475143409522181029431851613458921183090424056478581097577781374230209652249239206260886236740352370933066700210068928412380561485656680229236389722300445960447776616531611702305282467749429015209143039760869438117157097570936950729012017577507672079969464725526290628250963629655065178394538443798054250227898443970990595953294624443454526907091985155452441848453228809584089911192031087985336533656132608630877261450340278457407377071814009132984153968578825905821883781976039076942139385215332463189406166847370576863987343573843137434119633565601007878626553578641934761133538387621665370535322771448032495310385781735478855027797737767139631790273026621122053366502273938666775130488543387536780944868871868981710203795581174227779741781398374367868534143538162910821150647326174439171900316396494679189512502479949259946405770120560234021736274673006786562089469090467551039511432670568040972989199607779225398138683498283151385229284318021352987556345908288672346581310828817042791067541641029565887264411894994832024266813694153963356617278326679977527202848937080038222622987610285465513631072259506193238978891908101608104931538830360373212641800008543611606090425258644348375041723790344959230161447175044032027669661690598800364639801493707810562087957166950548535898527614856478304070162975426885165599708354965408207360186990423737637103521859066987676872369343750639539174842775352645199791628304655721533273680468187894592628364310981937540027961383094009192363685281038625435983527954193115069089684792165129704242397992612767323727852187291364174643976800389917669073630394676742922847868423253951413052102513640443194223593934024397254570934664899094285876008481118900476983066749621975802275120941240899252771780810753872737868383122842017566959271624507308366636190171279393307804414576395483021772304184428777932850769476458366939037742232823748052563978898006471512962621365604568868079237877308843556887604628070285043511343993791868730867857810130515779134930705225215573207387987852927374532083578522041045123729874239694310472159865072997535349479978401710194403517910686928467080905121461512383996689868522662949135027781948694481022920649368631034644365574576166011290236171315391052796465751661066317457127486511303917862416423850810652425214193247991746916931264714302035460193855188786220961569095461)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93912854798261386892926416906824660852023871025681,19148862833158561516751496166650394,305893210199757419438813723,162184964378319172034015058672116183582,297422760919493896913400352,3825489046408490016249500160089527118792211530800216027691,628659079673763162633834248751207851000522055731429311174516027959,36750094003724708786744,132938216032259360084288571514117042748,1257805267187630472008830813262556760519231,10385851542738455350479259406709314,769331914254901285074260753818579894272557426089538372,11463938865882937358054033907098266421454320497,6302367043404455670689994028701546882197090677746461193096,2278040604716272238664222847881,422944692793911720636801006714498501749163957292097786590706676649,754366137488768958120798682134867766405537182145360820,86182278104181276410535082124730258714533833082886539751338936,166837911370948624619168102852470911961,3464762923367724815456673847005183690192805784159791450041295435609068,125339905894640287702160299230390786834378921383489380830261231735271936107377177737966579,719025327675566575189049476323351978262820292832560719598497848531844511898341088194176706980277608297471]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1073097226182203522847054982098541129151633402593419109597151225629189043558234295028793186499989561461475658098701971771383949791769666690323626411397023627796997825252811782210197313582482751790405263057645443611807623850412480987477852102777694402693672256603747201031430661087052324278274655711424951735411217005780467056391834895968846378782442873369560451163469050935951656214896908951412760415545663691584707450798779546226082779825146602571738558777058197874449164906326979051076924113685023568427408080638391119154701971770736135701740377883201402276559774314645108961240455982377389526571637484361070677681896624253781677380009906313045353262897996412474137510243048447570025398050634114997392880508433142963808358488163248787922229230838717956677140768359950658491792803062746241723060858658515176663994725260779166246762213507974330860282618066180527644826117946385451772321643169666122963033965744431500645665104783291192430161892176081353638546482239336687134910833702845998512895471737688354790502293620399128709806108213291158640527276108717287599703333785529797017680696223248264000494162232226002765901644574209040169622217223386507983481901646051346750127388264987732259462278194123247348556033088335000769226076389804490741295408492380613401175867981210076843195614692076654066741544895517945189762463017836364891120933585476813513732140812111730801753996578817281762432358849624156718142994256141572419688302238137859693599046158750164502393003838190593013837004910293096033907604262499757411536397476692441031734271281387588987837349726180447246830014507808706585692485018524021754707154531159200921343677734099677603695871582013948036425470156704282230405187837831057500669120958635484440512094749232816401118251960896470886748732355470217548413601673687474310837992752906211066285250894301614984940265256587049707045300971640877849929761254703834815994244067279010595679231457736352029777637941093162116722098211348469623284843526988745560891250912477743670420753902116299154555871861355404056931991120401379986785363063342956011162776651122177522017806661813097067540724994968680382113246363485042123241313332666490548331676087450811139221157282624618320248431500276148509546988861812411942706114921485417525545644828474837496512323635684390848409340263629433970289105144463105585460326301044426504681733845843671012180975653262330609063849379086949560868935024503195803479716956123391316382525750407300327850022426825678882391303766705168766929309889920295122335114267013077113519087653542082246318245005754196884002132609859488964510163281977335550079464800836001125627916096936016780367667044852035314892926936767521567974117682462802132489650809123049519123306816134570109555847349839419994248958846495699410644875994010935319600901868525690631057029742721437806329059009998432182360720335026742263760441739203732)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769331914478082967613118993677388495577651206880638147,769331914255037404002717617154123414895135233781151197,232516303749074537589041423457304472998404952521426925265640531002438697498085,6302367041576151370885818317834486813493321706951070856685,422944692671216287626814531687538594546737630281184590262285776383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19637576560807986199197635979936191902235158563265336845072854816660156909418836324181170497433639331338208518064867332945352561911731806416033399744988918500287096155408243714870607136907638310508987074056460722368100350768244012441123629374879927516064398370311870545127364461914621612730450390144428824739873748647968654596648157213542468387430655033889228897782081498491131533144154102805974160318269815842831451694804735399178714073487580443511353389925217395491122812973449061615932631515957179662245258939788987715590784044070367087790949515741348598652148596250562989838556852219671435049299987620023871721367560875042521899136533870134738546658688516812555143414017252149187201122559590256213651617950832237542967553438584814117225860694974137286412371117888830226908251726140171427843477842010870688243172830895736323614931292194744690655483106912191325367028773123402747401432656807213113112836333621622197802501530853319189648491676233382053979797518599644847452761061056291767686703555898635137978472251275274946801349307192210745412232017577761335222337234835335468099564143422703858175213775222544252229786656508688493538730172104976080419066012320723455560507038741828791940393540742815059729830935564785689137745481647702752685059192747684983358956762638366085575126595672103271646622881232552079023847087149653625099325811351323178112563918263685716042276997209167413892315380761211091421529994246566639065361934978802542168756595727847213370192934196760248005883966678402486442603375273616092040970877571711674899702448119991118022625609665495847527866503260185196158890332550649804320862625757651858727866145884873156443661787831198847059816805760376822951560206712611896231391726143567829378344439023106760856114584258175374727521019786008744436355143408727169759890341952426824284245953513089101669716611772343423867187214105852210184093158949399303241730893840990787540266722361981347130774396559318865954922741261359993271881748639344396341755952143233809801024640622366396217627088844720132463521699833126026411255244607290787842913310825408296063023435323453623203561868812477205725264981847804146237970959600313795905243510993849179086652481572939337552657783384250979217487322593540810185367572027554194710994463323699600972016698717781357789188271296732546592629711241366061727007779870071136115473285196372547497084707318157578734853097257060582652596220370551214138099653941520438340143205472987729658468551691372466668533215737521787148810312857972700489353019970224004941557597096037259624354503223534666874963401091637428870218410299106045542706933490208054688037342653352803450918898992050727679589261142958676061481736241409544056289481723116021270519865070498881666028789047769376820609461979479690791979120630322563191256802235705482130609427789)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912587189319004525666595925119616000068045125267,218839483141150066235815572,90623360946338500466315861691114514625012232500886,6302385000508270871242805640644022042184997173579138086596,2416723743319369188481472018119,769334106819741944761943330131479498385641691209938632,769334106507460733250195050949579060650218822338230160,422945898021964843534253963732393327580034771245636836890522826712,422945898021964842802611088034417366486689812512668232131936139252,28383418764523448173908101343397522971410646521172152091708962056962979839]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8312203576608571871738055397538392874790703985377452207360251200751776256012843145240953996243072793297040802084882825411355457816762514904898557618816762128714835959838202362514766315287645618625577961122453391858316407464403301759148883201047489287854748938563158985511752134224948019379575310048950912490806971971568562001897892389436591739505205072085766730213994202005012217671573858876886295661675824658422561371392154359433437682371313836373933033056109731109936285935707568931987711150136863959117782183804807703656128838931256815211820452311340579248665278507548782812877709440239003622252103364635328270176951068747663110091935690250045806810181880825802688221249129771767253419522165730870549704717138077324998999363078041739046253378647386722226197170971514055568171581861814099532665022317043225614339372003311168654321771145574492979226546003205510402269109749639008477553833477814787042591843558147067670888379294583450857020868728566500815195502204753999209321967925964778297314723564937285870031327420693865024655042862917914356278391392398689659801422249162017043762903045515564335842389319576431625306053342388970286840945659260364339420723090354817079427811867596887733785267193226726940498190962056903632798723003160272352602677237108509685304117056253376173005236199854123655194036673018795572122029305989035577120582006778814010703644816816123892271953599243199508036826676707498740217093369301897537137340915098426261364485944170642392756399729470691867714533639180891825121015551768485111936295940179345773981376054223726366710195589737896912822236469990229325110324136972966403014531288909512734864156798864013992397135472692496043002293390266272783616263119294605718948928437229155576073080959481364784952883427850504221295653693187667209990987129126899783233104208138609643998680630152467546832826755827289651649307274417862980691557832790849851187807427560308262070356343853513533871338665340011370817606733937471728542541144265674343553365507083873053309039397237778102662214777992572353272482776444901731962892770240472067711522844304849386969105255006218318452899751233538427409544972873395245896176253862712484697145641941576525790480461457650254133210198323888688367682597795053578934149370757021058628536843923395681243997041217993389323132121383407395311799713503863086972682670099128823030814860584707611612163832777724733113299385066667919742083575086773776005831791383563242212692505152467009115082542525928962206078624038786548152088474808019988433525402794033180158799428963850236122868633269450257481421740959572629525590256943540132893351084066929211849133451154437981732258218510928983967930915586419193224541251048264952261700477168336657487328903131780025675846261930734587234563474262602763053891829887805908054171094521446407491403878597346527205447604)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93911471977831183060751939280644260565421654948049,93911471977828522413824303608983238927587098900692,696982703330798934585419044165379387537623,11330134397353536242894948061447794802759186661,769322778442371255615022716335952918763438263862442215,4327328164100861238906075286393399347223397990820352379760022752475384,20527620985475162873190742685006081,93911471977831183060781686109361698130894475114754,769333010381129283249420848718867550151977189755468038,3464721778320697848896281483609349167720885286292488234372068847532543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 14948346166720728890658398512417202116544515465718978395129378774438270332130109392989187076366162199712510763387630335301132033491864989359835473550998802769524580003881688567479440688612783531919362021646948413159409970350368178284485685280238398759803556385823724379063696342137838007757795180034597763190649463024149503540361828099996571839847235487430371700403516353606575703647922957579173653496712428792617303926631586127512308303927421293444792880182933641836902294314674985205898773827604993326503152674528627152632715891192385034820184944392776104026614899112077554039401803087321669960419207487408352376902134762236440050738610542077281553768767851648770599702912398874888513505766786253478146057922402290593863365393327410354992143087130879008180998202932955816755907899953943896663150700755713074769804405069194642335040227129451402084935437109284893604230417214073083961562752605742601667243452523158013155175477921534416525854773672695080384939133992464609129103751493009845994449462505702094327462929661491884567016717856610640711172901694557303099197496928669882879883525010362028172325954720259112586994172949452182428962213923355035750648536433260270247948066904083017074339305205791771327217347044203585819047359477687674838189495785591867236587912699562931536250523502967527976809977969816329632117132124322996425552746030882962879939456888704328497672184151166102253680109136012165958510994877700124440828983263759819740751977182297110814847989645047174368333959573209317809909498134497171662618165553451875559773096449441099061922698433650201413716844090745806130148814658874809827324105590158263168926966824721522345055574478566816997321095055043004958776082341729568653088909110126905876990823302192129866639625364896608251513104200474817493528671669256391159915051417299913758200380638537086697124876902165046753325559118345054159734674640887887716128831180586656461126274051074328907713112789664342713967081379357261929892583388395524072072634965195549632147680845521504775074423808209928698009989260173718314512298880259977297668838613002121592598302145347483262397639294238703782780934453873926211825428406364518500204464923761159744004371117789538582962240264136350806946780413207611491065591977127797641805194973193705189349119036736878758167075684336215730514666009233124198989472075178364875375864623614574102810272247759165796528040856349520628619016735885378738091812434193264553778500383575663631124762450472425800827366069996065762257638420619173901294601232104844822637376683639578785086025454994013766034027299852794805050387023758929862421155511873172279658692738282229482438420356202222547926966127483335474974626490636100816096119046062595102724957587850374006027116754198214442280316574542896045868749025587771903252110808872783433143698516)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [152211859682144786423509962238632802826,11463802731668520802468787061445279208145041932,19148892559435539750597317914147470,93911471977828522413972913233506352535901102291814,11463802731668520802468787061571404189114710946,93911471977828522413943213559831891741477906037745,11463802731668520802485718959129867103408897011,93911471977828522413913492111620456108929177238523,3464721778320697839906584912386971303676366973932771957661688438602751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 28050304842215575554454030753800249212711236743834762288465147390334105223020279950653339453389573217846232812490456443592399717365725150151055592174687124844862821817702264536186064797481672907383005282120154575521094431792937421330708192132477864959091495502623495802562782642873200452101136371438070488176388354525054600641587859904258446719803516468701675081956769466930788446357240736403974661822828297627909933381632087974200403414025958918520714067781988860519240051935965653420566904834033640494599695315813037547310099228141632650993948395477387750970042116550980793690687716105772075956761390645622213257900929776371906521796810537786540940409374114497475026106812949337552118680330838555194668709000460951381505679343165157455536182542003465038777988137972482257453444223188626555342036462792291379000348151979424336674451571396039298435484797881141329917840930012182052513269476842199377052407893026381289299725573323874814484185713620195440283617903365002126207158012235456107170775407676767576126398278765235765256346695030596092371822974745312521275073647619881862553407417412563277822436553652276162629860925453092915124603378475778685902108641283371849115843048593433871825722050338061130752617851626901107920195510093960465087105632773450837284741396927832329498830629005297694507283621623487471824311470837503743124666655813025288373658960007185335418299808679572946775388856689043719534662213043118384655915787984953096178998052215160764558550529205333928105690416280259142242531112125960448688934324529573854669335484423417059632210361373321822886000173780007580380516845365809620747995667563010040763398027106500031530897324384109827301400655151875714755499344527832229806906993616492438032825374648889873842041505338564325014598134261804086133760432849147373960442439486050359283547577345499227159572042028044409735311614932094297010034355976533548451840768701544573053943548551837285320396779688342353475956455938195267832337054013029859842189014527218809084767693396596282581503597704485507312017193296356365168842533469890985865903105990691020394279205008980550062685245546906393221798922718715111843146225675698023858307987174413272802179658559705695485361795764471967404959826252917842547960596166345124691489419448631687936976665432865063056988965790991837915602109780174221322617214151904238630604397010746021211813003479801744577755584325981912539652693982935277946734563262523017280101752820491192445474634954967072728733526748798012781007002157625404687139690642318327908302712223570638522890475623420750438956681202275160103746049854334116528619192790509810188240749599621742453630419944969452676337259465454838024512209777834289606646120328746188156291193462135259073450865815344642258936909595004943865792450761325158225437110433838470158496460050918383076692183676201848931888572271364857378686348711142948111983814401228499624796558801340785676902662943831909661478619048)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399389981893129980770115608086581934439473]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 50 s22 15360 (Replay.Compact.unpack 50 15360 5220401303811548905587262196165584139712012440292355641075719144029437231685628626533025488585199440246102364612926989611165547112135089011984615421301576494064587969650041941980041907618018993797688205928391780863429615418555682605425099211749159929939758557)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227936340067542536028160 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15409
  rw [show get s23 15409 = 231584178501592337520581971511847782520595442829027730227936340067542536028160 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227936340067542536028160 : Nat).testBit i → i=28 ∨ i=41 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227936340067542536028160 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227936340067542536028160 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227936340067542536028160 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
