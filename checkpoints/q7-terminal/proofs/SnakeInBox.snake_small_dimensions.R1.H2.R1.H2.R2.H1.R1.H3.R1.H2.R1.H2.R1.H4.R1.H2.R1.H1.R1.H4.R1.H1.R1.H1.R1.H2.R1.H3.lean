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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 1275125763))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 6198790635083801870468)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 114909770817679))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279848181766)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 31337759301641) (leaf 48929945346057))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 101715094462601) (leaf 119309428007063))) (.fork (.fork (leaf 101715094446217) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 6862900449933387776138)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 51129237069845))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 52231030431767) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 88521357582479) (leaf 122608365609119))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 105014031999119)))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))))) (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 25841275035683)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716705222823) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 90671650296583557193433100)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 103915460059301))) (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 103915728511141)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 97318524510375)) (.fork (leaf 131403519221927) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 26941189333009))) (.fork (.fork (leaf 26941055115281) (leaf 132503030849709)) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 7084346957107568115856) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 101716973740197)))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 105015777091751) (leaf 135802505339063)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279021593) (.fork (leaf 94300641436780481776877592) (leaf 101717107974313)))))) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 9150449853405299277976)))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105016045559963) (.fork (leaf 103916399583387) (leaf 138001394393259)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371810785588751483038) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 121510599237829) (leaf 119311307415701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 138003676356811) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 63228831637603) (leaf 63229100073059)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 134705812644005)) (.fork (leaf 128108474179749) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 65428391780423) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900334283)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 8855513644349823500462)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 132507192074449) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347177))))) (.fork (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 141303419314353))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956299993)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 9187586568371679461560) (leaf 69827377979507)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))) (.fork (.fork (leaf 141304224768189) (leaf 141304224653533)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358953199)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3424517) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3490053) (leaf 3514795)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3260687) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3277077) (leaf 3162391)))) (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (.fork (leaf 3375389) (leaf 3391773)))))) (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3457327)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723)))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3342661))))) (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3408201)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3211601))) (.fork (.fork (leaf 3244369) (leaf 3260753)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490135)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3490139) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3359079) (leaf 3391851)))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3309933)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 67))) (.fork (.fork (leaf 195) (leaf 12080701492)) (.fork (leaf 12483354682) (.fork (leaf 12885426183) (leaf 12886007872)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107233392)) (.fork (leaf 16644104312) (leaf 16912539772))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12483387450) (leaf 12885426187)))) (.fork (.fork (.fork (leaf 12886040640) (leaf 15301959780)) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 105562780467216)) (.fork (leaf 136349106503696) (.fork (leaf 105563317338136) (leaf 116558433779736)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 105563719991326)) (.fork (leaf 105564659515436) (leaf 136350985551916))) (.fork (.fork (leaf 105564793733166) (leaf 102266661453876)) (.fork (leaf 105565196386356) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 105565599039546) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 131956428636256)) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 27] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 3 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 27 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 3 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 3 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 0 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,5100507137,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,151735020720140,46182978195469,151736094461966,151738241945615,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,367281180872739,376077273894948,499222576205861,376077810765862,393669996810279,499223113076776,499224186818601,57720213547,62015180844,62015639597,62013018158,178140481753136,195732667797553,230921334984754,459649822396467,477242008440884,512426380529717,442056560644150,477244156055607,459649820430392,512430675628089,477242006474810,512426378563643,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,178141555494981,239715280654406,178141553659975,204529834561608,239714206650441,169343313154122,459650896138315,486040249208908,486039175204941,521223547293774,450852653797455,521227842523216,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,32174977212080062009435,477245766996060,490440443531357,543217001664606,477245765029983,490439906529376,472846644777057,490439904563298,543216462696547,490441517404260,486042931925093,490440980271206,552014705430631,490440978436200,481642737930345,552013629591658,34536448719079703908459,261713567125612,512434434576493,512434432610414,525628574109807,508035312357488,543222907768945,525628572143730,543220758188147,244120844341364,244120305373301,521231601340534,552018464051319,521231599505528,525629647851641,525629646016634,516831405510779,552017925083260,31947657341,33021399166,31410196607,31409672320,31408623745,33021464706,31947067523,31946543236,31945494661,33020809350,33020285063,33019236488,26576785545,22281818250,66311590028,67385331853,65774129294,65773605007,65772556432,67385397393,66311000210,66310475923,66309427348,67384742037,67384217750,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,274909317206175,274909316681888,257312835670177,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,556418656276647,538822176313512,538822175264937,538817880297642,279308438048939,266113761120428,266113760596141,279307900129454,279307899080879,547623101763760,547623101239473,547623100190898,560817240772788,560817239724213,543220758712502,543216463745207,279309511921848,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,270504289996990,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017925607622,552013630640327,379611858025047785011482825,3723878398533908715133967536331,290175845748689986590642380,295012731564574974149791950,2525699939344351588941450088656,295005647204103767823323347,30506011840789485172599468301488340,311907879299243541086212310,23909610725211147210967,2416152793,4026765531,6174249180,10469216477,36780085471,38390698209,40538181859,44833149157,3490025703,4026896617,7248122091,37853958381,38390829295,41612054769,45907022067,129757137703156,129756063437045,129756062912758,402469848453367,411265941475576,398071264547065,398071264022778,411266478346491,402469311058172,402469310533885,411265404080382,411265403556095,391704363136410020340699392,391706724319651455163306241,31289353326164871090434,33650536567599693697283,33650680691583862575364,394124871286943072905269509,33945864629959086248198,191337842970887,200133935993096,186939257491721,472847183614218,481643276636427,468448598135052,481643813507341,472846644646158,481642737668367,226526510551312,235322603573521,222127925072146,235323140444435,508035851194644,516831944216853,503637265715478,516832481087767,508035312226584,516831405248793,2525699939344351588937154498842,110874169628,26714110299565811962142,2476177510334501902959958921504,37635807919851809476898,379619974628471217820340516,305892768649057683332469030,257527913381994995692802344,2079954478262363281442927644969,2079965361398734984301899256106,276870726549865660946780460,310730390442951855835975982,111947911471,102821105968,110876397873,114094936370,4209126706414113260082641113395,473913975381508598435877172,2476177510334555939557612818741,494455678061052546466844983,23041778044314926414897535674814777,3723878398829110705291095970106,2416750342639204063090515775803,116241895740,301056917940763964056211774,291385511383846930658562368,278084965896596592349352260,31288614639056880046406,3268312835528038054057002471752,291386101679666085457367370,20203726420095426365493659035701582,102823137616,85080896402689045516132031130746425685,102286266711,113023684952,102284235097,2436495720376259463441191375194,297423793991242605182685531,308311653576219430940381533,28042366043830084112735,229723062631056051436032352,478750269027835068952154465,484784271504135513069195619,102285480293,696981374102783342633197795423551758405991,3819501137640591721,112486027626,308304126367774272855937392,2525627403204806843238224007537,162185370026511246986551563982979010930,113022505331,27747218134252147839349,470277161668759962972721530,67797605706495997883648211980384342398,301055294375075096216506753,84567036291,3119739471842978618173023195524,102283776389,2416744297419774144189433155974,105505788295,3723877189608053071708579172745,461828407236833154376339852,3763492480381354750471275680143,10304702164991478401066422056653202,111948763539,301056475002715806500065686,10304702166201142054406405964435866,25475914766627096899847914416869787,37192671763905632932253,111950074270,2416724951802412891149093212575,284130628156466261864092064,3525797111177821447951515521441,37634727005355653271970,301050276302176920407773603,4169529558678970041954773569957,114095002022,4288292003014744089700254093736,284125610047548079492993450,295012731672674566863458731,3723878399419406515654096589228,1881880445346907620353327534509,101211345326,2079960525695456527984223687087,302259054529800367040696754,297430878405763610013012403,3525793483219698919138024067508,2436495720376259463441191571893,2466273982050450724810612576694,36749283289814641971641,302259202175839138057359803,308303240906033336071000508,37634654943360616010174,114094805439,101209903552,295011697718145550341771713,302266581756288516842918338,3733781915305984538622387294659,691534197451538212190534726467527252087238,33650104160455031427528,25475914766626949163754738743677386,85080896432399607344424866670119424460,3109780340941191454815375233485,2357267558304590876233798455758,308312391481982579375968719,301058836456188620449812945,70456386216624323759461067773664432597,23041728506159402222755218484400598,111946928599,115170382296,461828554846790351815905754,3367340786149004507199608328667,30992789678531565930422283925426652,3783298311641415349487571767773,287752387290192786956325342,30830520495764186554687255288386016,116242420193,479948568225676996370371043,297423793991242607867564517,479958604479581744309408231,400169500385016218778800616,70457359891139638563532955323616924139,115168023020,25475914766627096899847914417197549,308312981777792938081489390,302259497341767518455140847,3733752895034952956850416652784,22716853402797709424417319644860914,22717170333583424789525594194350579,2416735828444972180940004954612,295005647204108173386584565,3733780710070000138491606798838,115168154103,3119720129029576518541408604665,37635771961429442105851,2292418513388356935669873788592254681747967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10788924484402835300362479538249855490560918215073919306004138939780403793584016886324611317536348041277465702043712166324608100494547885776694364029284170647019565364092132378239853916433807075547536754328968508970505551306938076204550612764640725140155416557174635945330452179515266246447756798826914550458925997012145974980427079692683020393611799137417471771579942443957392536032648904709215858304049022662300487555084301461476154839850395297556355108745595618242441851191523386842007092982222646335161322219689460316935659063553848851049765770744534117077169459868913829974441359675556397625441596524555115163736781314153671679928721599110892541589388852349739043640559569878432045262177768359579055163866460158179252888924088668471110541990106803159046827275662849198344400508869673562226195133312359807747753112171007346427348415262592655861001987145163188478438186774044387205915791884877063556353428708462233757840159341366992179322374101598062809989192987328040693702873996076008066640278014142744464397026118925230019176001288639424783033083023149422944759377906180169868506012155293369453803056136494933457178912323231315053053288449067096150339488205623440808618510632808291012732033746933924060731546989228496861262393945904042537804943820761826366357997280882520081982448039744616043148862753704073283036341045522322830154255516798186682228130722617107642940667243952123593965403473246320429510989790800264353879438669059859080942966853835234541039002181365246391827990592053021958133667764258811532873762558428369826877902872799558045036514265021862305519690062965992293361073381640401808106772300159160700950983918500465871981599974631002011075114271222147370322810777265609023618662433919180158537582668911269723674460117981457835156415242040085691547890798710684291401783199957395835133363373521614711720921768582899713721283529967999526099696636491615895862395394096742321786307769793876029233528938348811150612170021208616516670360553452975422884390158944459684889679600859643757305536885424407937461595001121543906624987408517311492596475271877879683078883732014127852422645634504708649924155744458851206519486951370857358583902678184668658419573103924302485140066813058306836509717400477980284763343327533570259880103877343853446074693537580052481703019635239207464443575163544183721281639390426853494471332345690385629463638197497474510677321634128985119266121635121066220776375545573045894941665812236393550539581512898071415526318938536039569821810932294756113183823319793090416401200420164848231263503384251459397356518588814354996639749601305427108262942286972735087243481278543101562770750301699113567874183163095971312576954379612971791933136320914375832162142469408340466685143963658886846323092456790493240181329179988227355684117861570746501754888433514470349977576710350329295407912115183488634565943820561921160919986302873544512851533482554162129556851241993020753837072911561809688924935206785233319673872059559610494283593701127517721764477500283431266574761465312901109973645487342403446688417071415285527123783573159356243717058524663375341450151358948466798986832144901202130394997063954511084719158365760440436745714082244984972877660225654007482178134177189505324021802666051846768650708574837416607597135089030991330773012719346409646938588550189001956289746583149694467733979981109644463945813819352533015644720641364019625328717513946046304375629270412936533201744301811202882314114531978277225675387698067762578902612897837288490160456418948744183137560705174920249487913812219565343762730564534071926011846209332154326249401982120998140427891048165033586634538254672541792577428054947127813620856212826240066339501832340468199448131275656320470312752826405265579411759400556840769325425597288360764023408288442321907729542593284687102819908528134780530103729456013606565201496108388252037760325745208832568541373619164676531200255152677197066933913478611127040257439858779593947532258271691652823102892895723727533831122127181762331629351982746681131746312409987929010735042134914167750642436511840332060820913925867142340978065835149875936766034480859464892664687486045848686337131703987795096275415992424220802245553805094468826600002468450480520119252416879767969229313876754086482829762575176434346086331213866512245016363792409017392266296767509260939304619032855655281873380978859211455751061457588045287440211685207441410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [253228318989209752806616308309103350274,2436488466673677722497690833411,1257898213499594034883698889222,227305210955793596409877000,303466651661380148934578697,3723877189608053071699988222474,27585315141253940271372237661835788,101209379341,276871759909884336914338319,2436495720376259463440117633552,3723878398533908723922275439122,3723878398533908688737902826005,116242878998,25475914766626949163759140548284951,30586745259800272914017127693324827,3733780710070000138483015848476,28558900489821458297999871284515357,1862074615562820714623477649950,22717170333583424735482398665904671,3763492480676610742045980365344,3783299521305122741453168022051,102283252260,3773352469772257303686535320101,3773352469772257303688145932838,2436495720376259463445486866983,25475914764209097614608468057952810,257528946796050270118351403,23041728506161468258095874416710188,30506011840789780536692826153062957,85080734083956028483959120700346536495,3367345621852282965716307153456,2931643918988356115240303333938,2436488466673677724694029636147,36749283285420354081336,2080014525801965732134944946546010033033786,3763492480381408725488492253755,31289353326164871647804,32027223089113253712445,2069166696128345225447508863902661367042623,3109780340941191465814249509440,3763492480381300654490599133761,111947452994,162184964378319173067663356096038965827,113021063748,36749337333016075899463,257527470516024240295744073,1709744115144786616921276141870430174122573,2476177510334501825987165655630,305885979580639835958940239,305885979562621034839183952,114094019153,305894981663805400258056786,113020539475,295005647186089369313841749,302259497341767517918794326,2476107384224474260752938898007,305885979634683029876970073,461828554846790343225610842,30506011840789780320504639868670555,2416716485041508486718147039836,37339633152170875228766,24015571418791378817272311907095136,3723878399419406482655862362721,3109852876785534289526578057827,2436488466673677744486849548900,2466199027616526871086307971686,13203369744852706074891194406604502892131127912,116241764969,23041728506159402222755220095013483,163514598081719703039442622885966910062,305893801864919384413311600,34831632655246777520754,3773395996563080669823899800179,696981373615926283982748220930853237166708,111949288053,2466271563903663596975080739446,276877368242553078756577914,156867484428278604078075700368811659902,2416744296976998197031158059647,20528284560023911955874328143204998,297428516934256594264887948,287123632921345234632269049637967237775,691534197289090745499707799550777822417557,2436545287220325404174139560598,658865096222756314780510634852445407810203,84416120145519756447639098199015985821,489630011036498777707057828,3723878399124258614864468775591,32470161148251430589097,232141207274246138462376618,454574999821002989960434349,379620269776376397172642478,51629088935201780688651375794834414090954039053468297606435532,116241961724,299849025120578736619819773,250569863037254002317940862994978312971,84416120135592052156078966266611766066,696981374021574484519590694426090201551692,6302337110022618790436580014438850154526057272373976929201,2436495720376259463439580763062,19959772940113096557003625862894520,297423793991242611088888761,28337117550869238256571,302267467254038449236808637,168166733312460863403999149590789297086,33649779844097590301632,35420667275173707649986,36601258895891119215556,20284846164662158320711406885868487,166172485690399667443894345174160053194,20284846158615905638880020959695821,257528946796050265823351762,3773371812585659403318149387219,23041728536384761322409794609124309,16772098722737419833344466591986353492928369622,23909772878986988360663,32321614270791040504793,3783299521305050712447506158554,696981373615698460698393135481845781009372,84416120145519755119347424106388558813,256314707179050564649096158,37339597123373855249377,28558900489821458225935680176821219,11285505691674873214525991508978034808782459880,37191554706249824998378,34240472037204135482348,3793203037191682791817545257967,3773395996563116707419159270384,3763492480676610709047746139121,301058836672403184003355634,32026394321216353145844,470287197922664710911759350,4248764971648702732980422972407,1355847134777397157610118901488368034288633,459410703171527897864082427,162183666145628865762756640558666683389,6130712580704553244417350171718281331874982873223518032895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 625554979188382637674281377516282254587970982589739821415553265609224308804624984691015995866687765348613186403675742793566132455147616964950707188488660434261369578035123787033172506987047706524818784196829208456154566681145522018688870903906930879854548855299260653444751509316974641204777180049751618474532605975314758341822649964589140325999101413923508581770251505196256310711971876034106524693314708963561362459889437489934799491144259705103666361969154394953168167782637176346320566152841496807011204981486599569559035384776342039714520063891459464283664405914795607231270540157208848866905889789795632619430256616229296107733837017282287635329830314296756292379275508208458702769029197524851096118742605975914007210513485819858993909913851540896328687766933640091133516326078603950430735387451649404357286573911566201005799307211465610019694566370432656753487510159655554280490200226331265913048737384880873567100580898908846932904602086098790773644514103688434243698391915693764057536545848980209472194097571200994950422202246411732351294732645738681226239102870207751226436129716118699163237892849463697492609942417107856902812645899446468562913130829839057200669579264009585683291292950476265041566290536046936003827593872968584187546437095497864135657838604629665549942924111855946820182878789172699140600950112755147047490630777433297441225845138414787406007853851447486021233495678010213423457431728261956179180171182915265432139567229151656914365531738206286141894514977854799335020331162331237235513898929601094424797430734882717739473469298950424319298944442041014937029279318592401594971397193035478283949381510591966518556759246198565965678682078479235125242100325198985564964697389324329088942950617371470279888036274080700140754292168382259704711102590781242423857078495548081108251130868821518042781636956660463634263832539173798990308021025323379366540322953507361246898513791876817705219070406306614985124903469884398598421944202763960257763280948917537514432115917272445384882829328459306703367344472074012522458949718561987143786469677244378263278811626490758967952680046680541546919192704908620485437096036473100855091033623514576931152482688909959400862168822506305334834136296755115426335404767191722840887270086901698818655606671756440032082141077706250508366148256144422640726830168473601129882520952594286219012479232233348081772805313126185823385490127162654392950567352236058978532286912702041739800272645365995087102291937792726333716233274920088960032750444580110039641125351931658216583946501718945524236922192873210742785918988172115427688830857550017277995410516381516821052171802399277484904594028363519762109988272675949923069334520847319869790123883031903817477397475904569903192713711713216761148111551225068311078124116876228761719432769579823715128003536755604494710288963064348878038578169859460602685812767506647760195394188247428582084214130986279932757617275204056114923207928760098755087550784241482359670148205101082118878822301053109827885927728221222492841916366979628208768746511624771694246428595023912922028844989423557320569701891597106317529227993839742850185869182860218986924782687271945473829525740730697142131821675374995477033866616200743162038287113869095528875734732955151330122142038174596233225711637022454765560372109276108267464440330848926000623207999890156817836)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [276872350151616307126080567,295012731564574974148908089,22717170333583424789525594193957965,10304702164986902995967419068748951,680637185043761743939122031412482794525848,30506011840789780536690616122512537,33060384698677232178332,2416724951802412891149093475487,232141208409159846461412512,2466254643221995685269370574008,28558900523671824005096054224491705,2515764992124333326563903804635,2515764992124405384157941732572,2377133843235266664079709705437,308312538371322039957984478,278084522940520851268703455,2218658173032152683010557220064,2387030109256474025168583267553,2466258271770738362762127217890,2515764992124405432545580160227,2218641246004390540363750708452,2278072040624667082946726860005,2387030107042468368978693592296,391706724409732243803739369,2466254643222374073399976662251,3763492480381408751883483223277,51629113449144123657910767595816984241336383615329435896419591,188758245818256041771140290495912908041,32174472690159777060106,30108185147923100734731,32173968282603196323084,32174472685761461818637,27451601799733551109390,34535655966782998517007,33945143970446965806352,34535439789602838222097,27451890065298370401554,34535655962384952005907,29517817271173190391060,31583672463447323907349,24795162540335207421206,29517817253581004346647,30107896891158669956376,31436639013189729228057,2505894111331043939924721014042,406215605132538870822868251,340930363831959589640279324,442483380261475680100226333,336094070185619924984599838,336094070185633119124133151,355439244482743809409619232,423142632894712303955416353,308303831273901293110203682,253902021312832249476519203,297422908529495076428682532,308303240906033340366492965,279289906697023172663088422,19554540751508868847492566442054962,297423793973223807016080692,1257898213499540007081870234933,1257898213499503969488221246774,3763491271455481050856539723063,3723878398533908730530352502072,2476177509596668168808595821881,30911660032861337989466484223644986,35049271596843900279592537636476219,84415795567524424396280674722102875452,454574852247050402700891454,10385831787687244639828752843969861,493256788495342665231177030,4119990192014934616617689290055,493257378863210619048629576,4090253029095270880087980479818,4090301392622498481251604567372,4090296559280619463344416560462,4209143638755366494641562391888,115168220497,4248692427096181505826641581395,4248752881947676631531862562133,4248757717651027156438692468055,4129915476241102157048018441561,113023030618,4169464264581917168233097631068,104430540125,475112864947218479671547231,475123491568991181428036961,106578023778,106579531107,107651503460,107653666149,489619974782594029768021351,489630601404366731524511081,109798987114,282920816586847326348252523,282920816586847324200768876,282920816586847320442672493,282920816586847328495736174,282920816586847322590156143,282920816586847323127027056,282920816586847330643219825,2317687329479453339226283119986,2317687329479453365614562579827,2317687329479453352420422849908,2377127796244516975121124038005,2456355958758781312716815471990,34536232493511633540471,30255578934535570724216,34682797512225863112057,4863953572553266556,4863988756925355391,28337333750042583897474,28337045488880106608005,28337333719256258319752,299849023030893115283379593,32470161148247404025227,20284796639806441709977091107198351,1257898213499720155471990953361,2505892906980683546669371757970,2505885652097600298778958632339,2416677798529620899475105158549,295012731564541987458782614,19797969280834683930549271726265751,166173459780896683451945461498086233496,291385954105665107338073497,295012731618624756815861146,2476148492572930182314990343579,3819512132756706717,2416735833167861145145346495902,2525695107773648276458404779423,6253324199153043715372595002687918445378619028803667629473,2416739461273719756116578145698,4576066273292424612,162184964378319168934655794120283395496,2317670402747001198388252251561,20447046011897116604632826269275563,308312981777792936201655724,30831778316589461103425851427263919,3763566225299181169420174005681,162185370066125326029605977209815700917,2387034944959824541282809681335,37192960029468036306361,232141208373131048906036666,295011698492852656843920828,696981374102832883205835612903788915725760,34683139858365310703042,302267467019820483630142916,302267467019816075650635206,1377629194593401295419422526826369738511818,2416739461273719753907621893581,1881891329073773311748234581455,473915451030958104606414288,2060145022143431263619228374481,156867889997223168684656616128699700691,2525624985795799388758018594262,155536227854754387459920287258294359511,2129510768264001333967905723864,308313128739189992433128922,2476109802223759500195002422747,308312391481982578569745884,2337456890013122228009368131038,2436525944407211570107343934943,1125555035717727387621891896995810424908734679542142435,264782796933714012697236965,308303831273901288814613990,34978161647371867461095,167503012097160015910174668602534073832,295012731564508993519982057,282914765478284221047969258,411048357058066173695497708,308312391481967185406957037,3486308759976618446889656784366,297428516934256593191146992,101211870705,2047364697973484414159784232609026472023539,3763492480676610673863373526516,28883389355890008650011861386040822,102285612535,2238416850724273468736130881016,3723878398533656513547049145849,24015571418791378763220315990955515,24339961177118137820708011818653181,10304702164988673919436088834692607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16906791940648468035326708864271881417389110541421656042722892710209763244085933115201602062385514905868505316134845739241454700847739781565082569089522707309992162687713862815298279443600889821879149377475971375237309017012763054614416549159253387276067344735491365378760298687108288712804755792279576674293933804844106599650586072840579889443182139231699272512580202265805934074128789552161287367084231562111363196849313575395666738698005167967652220984512158705950466084207458116503865632956779448287838424377132664320918656359346966587961928834877776335818153500732371518598253606653902072695364664308172638192279649175053917009870133263218023753958993735999252440452553687750212397305535670854762112214442518782227906380568565924686567763449898347755606909809840860274883036509430994123672283758815603784188593598226632930091269479434324085785998787427196176317177387182362303352268982229967898147512041614459771021528790249821806867793881158666749413637283735974349135590462733378426988109457048469645163216486526514692731350484647032846822553525326022005917916099395760149282405186658564360532011561298192459315302779862693340967433555613776871449869433643320035626041764270098157681936379110354148699548589498160162235914055024524026762335931912338874329391240174046420184655262668264013610221498962722148092753498564034000987871425148182055772815745949020482273079614707070870039552625957139382859068397373757485209389526545912563543800387233647686355824312033281408230572427853166656094644068692782445506445807932176131619708097446604316364691607193654748424250560650067013378642084350036892282454208513049641660572327258217493553425455883480717070797793903987397713638192153700657842649615283735962247128619056423786261484866601263349794292446932570570309676611586318267462107970158532987399169871913636293951733166165028964073883653326445194585583472368335799479350596985154001730488640589978925652789187260984123688755197958733410018722366354685246826858304082178951241141522188151214688595417174576007118889183929279872084478556108868775116098783191735708896521909453041530105443488954761782281690488223397441788485398042121066433058656132252177452546690336329309136439348092521429433798361699938483918367074449541639079084932067730767458457057488606128141941391930848380694706171061051797596227170236742759264512980368571373263965906000374139722743624891345086489733559092064941885007403720060513438764585746997590517481313364553030537780314998225938666538329492484537417964182187042283351707708753109882795712335562973236839751561578592069578882248930633148819867058712022801812233340050161257409298833044223585002445018302691709131604428047109689527123306755603729888144108461108925254463412780727459603267474568026346266210487368967344705982825382783755787975800140668111750099264013010835099604449157445682790717796610739958645300450355189724824107008226556705800006676183173868068226828631512549327010249399215223671732602893947403642524520177818955855474462804347245495910376821049076773839048515066765860477924523814944780085160373472895489462560610272270651428419389330559100845403920155971520037666168650752302462740808816380870529727874711493481009365888991806004815256405108428405500293381873416941399074867729623205842093301916212418000672758901217628284616781662803322560469195005788798815845006147416217503043520968971858099878305362966474660641034217284317472923963248206370769040398364458108586341609748065085262585822849490735917901173852574916650042465876096084696547595076031010587732)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [71783180135054858235495241966531974659,3842681951956134581177951196676,279289906678997778231399945,2218658173474874540779586459147,392916535835196397548017164,28337567983399742739982,32173968282603196487192,34535493832798366832153,36306615475246240863771,286549955535177423356171805,27585225980556892053241344731944478,10304672454428764718536550725424671,299847992103104139846981152,27451601799733551273505,305890702469599640033039906,3723985993964926174641591162403,3109858921414632362678089487909,19148892559436573398894741836928550,483583020178604684298753576,2287986436843855914930518726185,4107742508908418602,2218658173031756291474678879787,696982703249649489134464017534816590239277,37045314008291889780271,291386101481450518387627570,291386101679666081696847412,297430878405763593101481525,295012731672674566862411318,32911838036754411623991,2416724951802412882353000191544,2337507670653596706381431477818,295010370201160965587342907,265995560126495510560413244,1312271051200812583571164243902809201710657,1350403942564537833399225782042702287705666,259945322155253498645157443,15578742729772703643040896451089991,1350403944430539332438731522341208832808522,2387033729982698209565729756747,36455018197933184128589,285340734711792596531975758,1285060426603059688528929517060357298853455,298634195694498312483771985,34831632655242214118995,2436495720228595419067758450260,1252380688629317647415782936513765103900245,2278072040772331193290857649750,2416716488878935716590216943191,1372184672503439754331684607323863545419359,286547741313379242513241705,295010370201167567220512364,34978918342278345528942,232141947287938018852673135,3109856503562993133419739551344,28042438110221288937074,3549179592655148660,1328622551013761494998710803400496244594297,1361289658887129440048280389664088835233405,2347411190672353560814115886718,31879811277092125316736,37192905966481298560642,2218641245414040686809516611203,326702976312435425697340432300685251581574,259947093583189105867265672,2476177510334664067738701993609,3836152894397205858900489783390719197829011082,1361285005047542413680798311528592954103435,19311171596153290128352630305920656,24339961175909212001093382643947156,301058541308287839143499414,1361292982525234388692270779564035243087513,36602375944750834128540,34093618750726335108766,20852842772501821809555395412170399,2436487257009826217531498337953,4143813095423579810,2218658173032098639815028774564,168167626213903181131345639724951934631,37634727000958949562025,3423140386208716459,305892768649057679571949229,3763488853161210035830299432623,257529537037775644066322101,2416735832577565334785567102646,2466267943767591090154230519480,94767126205,17525824341162468728607610947966656,222466703393909317098968770,304676020545159103629891268,20365421138231644363140675460994758,23204334450932379557535878146889416,270827720638989863851169482,34241282748907394602700,696982703330798934589699265315005591983821,24339485793635942417321298967959246,24339485792427016597706669793253071,34535439789602838320848,299849025120578736619820755,2386991415807583766335438624469,160191122354921565875793815566815336154,2337456890013122232409830594268,37634781048553328580328,631635859755516942799583184777927449515755,2387036148129485328603557598956,36749337333015270102765,696981374102783336583550101968689448752878,3119763660248158914107237439215,2515764992124333326563098498800,305895129976429699126925041,422248705955572,1901671769201714720458137409270,305885979526585640750290679,2387032521352242679496432883450,11151712112846314364934975364545932863846323969,36306507388855183972103,2476167837747515523384649160456,23041778062448813709110373809428233,23041728506159402168703226862933771,2436557382677474330519436203788,342142536692963524563441422,1546370692859918862853756888927043240728335,297423794045288006176937744,579285906007988436431581652728403278976458865303760303301979674394,2476149696628070683185024571164,302264220284781517201020701,34979170576848733148958,2079966017986579111548333069612506427528996,302267762492004611255801637,2079970197102013431823213238055,285334093019179959473772328,256318840042486368486102827,269618795414092307576657708,34535601934582855079726,295005647204103770776639279,2387036154918913922263687665460,74445774203715786664649797383481399094,36749301299813494134584,257528356446190115056555833,33797732162838648166206,3723878398533872664338930374464,67797524626382444011397843746247808834,3367337155682124784364033808196,2505882025615091126907235735366,24015373314535170207209913720805192,11107110622449821144963046994798001462022510409,1990845768713719373350840833866,2971226561680780267947893593931,19959713518990767974763075358463820,3723878398533602450560311924557,281709381649664939238496079,2387025270896468041701338912594,2476109802076023411421133739860,308312833285020260097529685,33060384707474399074135,4169525931606219190899060119385,4090301392622498481252409874273,34481304688683962324103680413308770,475123491568997776618755940,83086161844304760256959469112122808165,411053226980487224038823784,76513318761,249922448552426884191353136115234936685,34156845574283226654767691946825583,85080734133492976262689068722957358962,33797822254624552359797,276871759909884328860096374,3109852876490368332564515100535,20284826335851861729320266833139576,37634654943364911503225,22717170333583424771511195684870011,3882326258719940343936451811197,168167626293139807307389284594804070270,5709682301696517132684382637595283649372755844,37192960029470452225926,290177470341320526220236682,11062509097488693951017125307846814380531062668,33945143977044304172941,34535439789602838386574,18175247753479394779215910989207439,304685908918776304995669906,307104351286161486278301591,232137076789023220387846042,680645826161727554313344410589044968658843,3549205980934084508,232140766624200333775738781,4594082886394812318,3927605124642084767,37635645810052944598944,2525689065948707464516047214498,31436639006588096059301,37340461887071689807782,2387032527107716926675613652905,1901671767873459075158502283178,47815762257045511870379,37634745028553745962924,19960278086147424687383575307229101,459410703171512495842432942,308303831273890294772242351,276876482798848542256011184,302264220284781502705276849,295004614078322860752017330,276871021877967608932833203,308312390563164690628417460,499298908349725261288806325,264782796915679820830971830,2436495720228649453464509323191,3109852876490368361153159927736,2931588307957733810748174931897,3525804362961725590651708676026,2169124850849731419436969727931,1881896165367509749794790807484,162181394238419629127263435800323299261,3367348035571725408464978876350,165508034338067274143738734399155345343,10304702164988674459868046803376064,23041778053986333224013949181925313,1312287004208619690571254432823024769505218,1263270388984785606976159265425265105311683,19960169089388443691848181800867780,83086567492511346599498405828904490949,84415795567515960144007297550290393030,166172810535768285987940306368754325447,85080734083947566003203784101304637384,85080734143412215417198796830121138121,169496691514600756586147933799960254410,85080734083962073113039159651401111499,11463938880508502269021346771111344082624976844,70456386216586847059251190246918002637,249922448552422045979533735536020297678,2047375332365407684828060050250197219022799,1361292981876127957943324530677765409249232,763345238440767760225959042261213205674707571473127377,305890702577699229794441170,37339633152170874705877,276871612173769171545462742,11107099728096437515142092565397331026569598942,226095842306254599969642463,2505877188731221047675273091041,2268132247813176961412035647458,2505822781313395774426030544867,2337514925536680037839022495718,2931643927991231931933084915687,2080014525801965732132583763304575209904104,696982703574088819461061451322748981090281,696982703574088819461061451322750323267562,2268180609716298340578940164075,16552347919230330174861205494044652,37340497948865331533805,1822441189426233095544870541294,2505874764828293120124231489520,430393531643407235837728754,19797890041790804217986280237176821,34536502762275232356342,274453169950472785764128760,156867889997223168684656622728185387002,296213834703536110908839932,4090296559280673508740310439933,5709649635919088655512741982900857830319364095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 197491058225782721679434666659533554098360890414656682678272988333590768690695191550797879246539597196605134669294738814931363722621110390931392187695634915357633991431334688257149321715656574533289701369838610166881760234504735853123241825177265498269502956956415585645035235412618299576231353942069251544218910096670288437855854325270662256179839244077662292483298850384656545199756502414334823081577934854518675934759622495501514094864149535024959706724524532844561412459915122984649865047957858174039739719540765617997998815577690667380189293721607003844826036924482167762194555898369174232641108165101508958302060953040712286263454724099864368908431176331664910479400817499335609984982908736681989677555173975490463815845316509237765264551485844208018893296405374781298330768388418229572711347181125509854414021328673277570429120486246588986903445363832810902520837362652801834032571431766161026577112413464334969876264958978329913158232044020830202289138120001400128421909041914036665365433577508493411564155433925938609791669640949660738542424987142070320418951391134963874674086374097492362273244772448726228513186225597893058399965414950338463272906265268809621727596783760760592802984086187213362329758692092471014852152538311763576705380567096090474223984173301025081767011581152978906665926437111500260497905244855788553531334678865213271593856122826169626548399560423558087747084105041296306045073912357880843798150192154238250506357718695841471502845763999880847831108270310035918105896162806404368772348886236894245966675528108848946015795417893073407975947507981966343408227533355167157766863833481657741161921613808673306412424930275433382003408856876303875261896663162159331441006877411650660885957226953542443276905586375283110217440981067613576519832027973267712377387762919137846620703472990922627014587628851982843659774119734609975617507765695672428868716779952917107687549006043482801208817310085896474884043384546514943663057248819901169558428394833566259141133421797044223367631613797944503702703635634781085206247140001033241031454712466544546667035532531355052409973928571662169328722591009856531038749619536290162893971115525443569584843597842539281676504828756134544679684710723148339823747887910875007507866953954951451463610956313953178783304439459217304375306313704245991567481246554758398414042831366634731228099457426937940063537000669638962140828831828152007644504370930837540573268729800113187788290996179212213081108276468000074107205283352049689251413276234256262704432342258473236962211047702497496570404781690271198202665129156080238390588913034963811411417273036932434839867766479786855478059578830259262204629391887147883764032089096804695505645187960334897940484926263204716349854246291703470904318144639694702433227214161992283117838785478275066495802711118082659084225418018038693008648273065528775823735023330384380721977827081773101415476292307192440432951752409705627581433777731043381116217627136069917219113838732069916693911317864149721211579733911570535075490781076708533534707144680409534497175762509734826881916950565931031787483051709301142085875167683112593682287464403078641290835243818562888343259864928599293116894610268100113767838719548948610635551574938445816363993765219790574228632458829259740621956174374015866601643339468561496476014602496497123885995222798209911094993275390284486597996998288751103913032643608161887111139529744912706013493461254410800631333282060131005649359645440861195105658626963390841186863739095334354163590364633266018800938103090874575582420329660449408023881820210760576897523177590701053967318975735415238808449624868698686360283176624412677902979699998061106984605795285278054099259778756553392649241311066182006189865156808800513340311686704034283939638424593761485117700206389764225415164450822114867870352840237319942587285392714532411226468146393847343628836629528768019306496093306183306634077452072799458989382271137410103756558284408035669070226728180027001047368486)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [168165922333026846161007245990796728325,1822466577016127052733388953606,2525695107773648283055474546695,308311653576219420471171081,1399410589795486789484453142734697555499020,37340209683300512241678,1842265156787323341012868405263,285340734711847580704872464,23041778062448813961316353404704785,15578683297769009288208008463947795,2436525943521749829174854391828,276871169560024181851691029,24339485790008722218605243905120278,165508034357877941549763662685065451543,295005647258153567937763352,160191284663678515975019082395018631194,37634727007558166059035,163513705120849009428325977458597369884,232139437827973541247883294,163512407106055497606972960848680130591,308312981777786339131889696,291385954105731089848113187,297422760703314519340652581,165508845664166816709109368794273290279,1053714924651991962367140609291533174364189976364357674,299847992103141523242326059,276871759909884336914470956,301050276284162521898817581,2416716485631804297076852037678,2218658173031756284877609113647,296214573077765996479420466,2525699947904559663630645041203,227305210955813391914637364,2337458098938941842632099403829,3763488853161210035821708482615,276871169560024183193868344,162184639830051325739460424228714715193,8563954436618376301135137823358614712854124603,28558900518836120726630940724336701,1344956105193903735217760998165697771083838,461828554846766162560096320,302259202175839142352951361,2693850619857224027070871640131,3486193907448908450652113344581,253902021709162212166834248,30586745259800272859973932164880458,301050571432061099081242699,301049538324314381729175628,3723878398533872686337485445199,3109815400085126236027799640145,24015403058946036005546125238114389,8564063334952213800136677870360157295491618904,34683914569881133914201,33183923690242615170442493933328476,1812555803146926324958976579677,3783299521305122741461758974047,1339494970269310793653317756845070382798947,3723878398533530359980925163621,2080014525801965701904715870424972638722152,3525783811222792113366019250281,1257893375287558382342231791730,155538175223607765171518508151464794228,1339503611224640976504080513083081382500470,20528175646692177491518796964305015,3783299521305104727055732283513,22717170368644487329777069427562618,2436495720228649482054496196733,284124281611710407660214399,11062498208452790201900004129130618266504697987,1045415228786829455761797949068030960081028,3892315606715947087957032310917,3852701525458814919160260335750,3971543769230211425550576261255,4040868417629307667988055333001,3922026173857911161597739407498,4011157856686458541390476351627,3892315612915062035000160426124,3931929687973079256753804286093,1045417887567339584087673761923824240171150,3892315612915062041595351144591,1045417888541014099398050326985730058033296,1045415228705749342203498732358870035994769,8564166793420803048093654938728425091928103058,8729669328988292655387088162016963122824259387315957405843,84415795567524424396280674721834375320,2416720116099134412850043918489,295009779797226828402890906,232140471368281353145555100,28558900526089675608294316799989918,165508845783010271029999256279255357604,11107110622448441762810362592906628391737497765,8564177683784798918624673400602329491743905999,22717794255363224567140947824515502,3723877189607782855722345994714,290168910709783553533024743,299840317266700586930936297,295005647258153567938288106,3525799527258447132141183703531,3367337155829698736953710189037,6302379018583496550772456178729552751406308945014964525552,8564041554221706822344680990775962739557997042,227304768017763045266856435,2476177510334664025948669975028,1388479678179248478311899987806571508799989,308312980876996044913449462,8564041564191484886412073676820866642938567159,1116253784561229400498937749840543069772280,2436492093451136575180234332665,42188057178479930606330193439154992641000000479984702133695326385426602495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11125327140792891037339073640069498409929668231450314016204110916005781011450886142518871423277268549222471133066862252499806417529447154629038627496566329218680926799944256246828635336060960981696636891705126593154030693273932987015914501624912828876108174338508458878613774756809706045088001173953886904127132595635616955703764760095979627176125595626353454915475143924357815544528838572355200969650003303135608649237438734003742584864505002275413042955922949034302317345631835652169113928167586981261991578895004111138481307028588959339730553715692589458983609233749550307285417028727644933879601584538108489856396407736366680924093738476363797607770024846904070258752192510312697047073387315855993133139711446228029980892381127546523251518115654043997966236208203888389044190495923252190281069694856616646709674219646517016165535144818794032096064254640736409941835645768604398131133243690659068630885538518912619135863703974440755311650470748127697451282882273359053601170121189762212914249407972150880737594009035635024392589611477568587540210126223118297134330596122657474513385962673643170301159463846303465243249475698526472489141708319352269549567882643874189543897333381997826649696554830900415829995100575158160459276508099327323626393870736407450460320610135256321732693623038436871031787079529563018355670376283062339849959650145916364856644497939184332934951900807613174756451215151568239303305009233130006974453356564537390696771258564602627416512034309331269147234036426441445287742785721681203139041505952623525547874229817726883466783388640069785590638129603964999442939942967447434298717672329196235320683582639675986653097315523236514534487586720001299857656494585699695486549561869871334465749738561822669051184558029507156716994731202223314177349594088121631792115473761345279266636714494734283425303353028052055870034014950931195006963827568696145137493826457129316284877443146539884571162449246917360759651276845590225841876176151389228104845972574667659265260635557882371646084454071516197844801269583938358776990258895909470014033487399058053253278103836555937865450819302974062057774514701754941626525559952469803302784472982628838400193283575306140395892787221812538205458909235528893808723738447295874635923758535193340296097541902812539482567277563305625303637451189946289549880252234758704912494243608656508476047034380071253574697840029745381031300472329364756568825904472356830486666993394487678579082700118275357554491969830982838832046501419099315600586728272203966061359976649669919393471410737507269556066465890450476608431893594958943852253534447474519023454937510264863934004968099942073035225250300581172384599988926858833941507042103891090809646788938487760356806902736681176527763732700248771508927802227687753308565311494776371538281233539123186834620052941450559524996633188848586053904562371478359129102719646041316457351628181111516515794186002749287154057099756883182763742289192998625863884185721341885410080865219494514325789087254689917370090992788200811619914789232670976549648823597920274372871187684228569044705960153406655134930239278270376386739768417560404077737247227019535559989061736405295498556421141359105279958633230999774881398419035699899056172320466443860585433246691743995418269746)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5082265909347024365172429729487232281520630113186123781334235967855109,5709682301696517112872505862614483629014391303,297423351251339651318585864,2416686261453242200233012402697,19878583880573357099700322149079567,769333376291930731295465842115558753395395931843500560,50222601286724268922277496239293318958404584302352594792094228,297429254335577019732662811,85080896402660023916952910240332814876,8564177691761140488618896877114587521797528093,664292329748109851069134687919590429301278,411052931922660649335396895,664292329748109851069134687923989281118752,1822468994720084232015351912994,4040782583748739252703300098596,28558900518836120564490359022721574,1312271049821390833731057080786521673439784,1017742977359174497359061725482584700300035361186454073,19148892559434359068941996992371258,1388479678179248478313523301285057949342267,257528946742000473761552957,10385831803401509659648809564412480,3763492480381300654490329717313,2337507670653596743769121790530,31436566948994058132037,165508034338052763786771932746946189895,579274657343784501690655370805927760746330578144090486994442525260,20689959498928633422456391489886797,32026574493789018430031,17282514680680630446739420717521489,3763488853161210035821440047698,37635645818847963880019,22717170333583424789534391629158998,257527913670236370182445655,3931929687973529689284308769369,5709671416650406830660932685166198241970920028,3773381491076774974134491945565,299841940201654579430201951,4169533181028651826599611374176,17282643431280419404746526927559273,86238811389297922294362950716241338421371178326634,1045473723094946712553538922791255473658478,18499667235662476670417514005666415,162183098000445252827989659291618384496,24014927625895668190501392358087283,3525793483219698919139366247029,36749301304219057396346,15416453767772203485967539201743486,70160420067054670123228758516098043945261333486216,301050276284162521898293897,297422908529473087269968522,31436548934595548846732,5136185797257174057722067691768404767811354496580367894501329922628245,85080734143368687593267697174912047769,259945322245334287285590685,30992789678531565876379096182626974,11106990803175119096727528537494828058008984229,3316474990580895757754214750806442875235919796133289733185206484998833,1047160339650679627591563777146815137234564415691924538119872905873902329857999627281685715666,15603905016938375450378520807371567027039146345281078812571698858711409501007162284797,6228816243121226863909629223116287410403103902066188360452,2436498138079459798265374579475,760343313363891992106192396237804159391348605891648278,4107749086650342172,1901675397012191247867096079133,2069085621334546745573624044375286811106079,90989227168092828096227656559362887418101805095725,50021733905476446985656592044184847149369283352695081166445367,2436498138227898598116036320057,301050128710209930880228154,160191122354913103394714178018261080904,15173054946590217608693901331045193,287123632921345231827787419304745278285,5068889624496725195852344583452143382836150904456972850125667795999578,8564145012689565923378682229689880355033717595,257528799204034895367740255,257528356446190115055901536,302259054529800367040469857,297423793973223808626891618,1285033838554094122257387581832923357125477,1312285674331448143009498852656150078298982,1350403942564537838235371818403174439132008,5910015262789388977668317705763580046412148816347312986991,6302382011738849804461632659757205598178850181953381899121,2109672296302391399510814006130,1904778084766471117133716923526363698301354977469048971689086203903741602487344110,42969295326613440340311740159229501189367796218162925828270864546368144866857069400022482104158642172969459905230277076858101549090228297656045774214650518156024831]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11185244958096243233208113849497384006424076610640427286880378715103213238977518361140822663983091991076881959556493653399529851811075375937042636668310688924959262538120191803402187586779287661258069525688422687046236630666211037283360284934025879243842181228597322970592348939355555803159080498702721277565370949506054212084421629676289835566852728648366611727440966239857981925055821698632438311677298757212579205548647210903358237758200963285244412066911982670873052302630891378931205843921265916131340398654427372704314934425650164397918478871936479560271502580782825767229668126236878929573106374497616497350617983015215939424666369692496139725460467191606241356703938259252489859796124032522782789068279095224169242947475972820719885724804213076936410394776707971149854480495692915508316947980188719750323654924328255066293480565324417719247788568811477836930753762457430148661652075745189885695022994218580211670634846887132101828216522497510525568717429852074045123001780064520409636119352436309874953605351112178783079025448996057758434119917812431738472173271885667023770264506907879363205150744281139659167182682613984508695705700217862555060735909615049260687833645664130098646328663242581033389331530182592309630258915875844573532839076502718221303926304988799842569999475266561095988513480983751607731626084159148193895467497236709163840867582221145551738211197043176145689258627204435321956152713447024980396470817054699788939717255153104342710209373538294241153236427756263087815454027899123416272327865499806804394674401255677151740065752739920437874845066437369144496825859968371834661132125275867907071634004215188081780281826228584406245253730493344963739426762577067399114393305180609487402315981925465603058743751101382346802886175118344609400140361374191524852608079194840207234982994561453178743948052278185939213962564508701984838914732346415634640570836938811928159305423396914774482054513786617702861064153408360669076616247430948332430850083723496929506658590749527279825120818984140269022467690696307202660409025752414488455538691453563901148788706117434002576212406368275894562831477054930677010627354527932904000479358301010186991643420205086637533965805480028378907021433923764712891220518606771822743024699876949732392853935508232318109146342766649244893832318421304811134891235678963784233329400579693044328414163183207350302073894285455763931326350402707349998490813141091504621100988203212256222875461543710877153476523417863851141987334398406973253533182218003573873508201726066377162499150478828248553926242400910990649418948930923591837461431409110023086708059847800618148324545493154149681341554397184251651056899962148102076780149156418534618433144364254597661210913300449389673747796695758196641778022373273850199430005395972826121209532842500191200706160394497135448021702454662174115546621612921475031959440980631948126813557713319248499590417091042155354922341619792600706791464343180955380274007320182241389324131294107413319834683224920591764011196676046365105800632669801378613240399593080521053659617048088131309321831772773602923497167820740489074780076695017159911916178937)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10304702164988673883365509836872961,626975805329244878996587326624786649701281269332855326501941484824,164179212059802700134109634757541240164,307100217017585012958993765,422942081396894364209542824989351939553938186293982179032875048359,295009337021345646195940776,127826704231536115257287039064265607935724457234440811447185344575869200354287902853602815]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 425585474450780834380761762845008312783693589911549417504878399821188439135091989647130131144931283423553473261927926723619559666186713250757420432180514628693589782748775965727323932937977169093971602626079220219144681002121160284636699249312220444201661417924220100140651753846465681694969152995600098146601636775683441753723887722025602900301323504129504512590414760168276307772441424214489826325882229802307733588341320340677202073309673971635952424221418347343621071372800824430225022901944698125006895127450397811280307511304322654279297573654771325342699197807390861698812913023723037625543534565832458878307797714625353118284711635439555232151236246668491034392564183018711944587170616807962116060764189502312498588835063136028942365202302915181444723515370294932227791495591325190829278569201018102661514334068201641176685567905182597971117446199313034496555419738057785341140447507748705417977343919760488098250310364473420192194127043044826059107720754266999170387469161986232246392466640108810130509814038681448551643773843202785728430883271930131371120040492679669012609175303428296698300923942894962549231586504768711806019495585780400373299251601783070385421480949917716084933073151676646163990476798765939963564856931633213299416339223760956668209214261206958164681441001643239968873977178098576300982497681057009137607622075736378772211486356652391087050065396749339567345517353619797024139001336214160965071251568143948291775264445422652455913175113141407666729914494123254567951090227341850707095212727065523581131323287374626254959618079891325679732966248550353846450169112943076250537705124807377488233185711379398022940722400346926622072581515781988712211655991643655362820994487900035229415571665781673458803706616710379325526580055645022692910392741514909275047964925896061776591779918964255046135446476052152230242057327229179291400298234325952256594146607902658750162618975871429591812208046448744267010492673444015473853553620532456265282208264246175645616391482100816584191783462696001089061506237485990976820749497797913083050875844446306336940204604412815041540887891875116960150537164032279934835023516328242484858041837914737695749737147703171468982542060360014298712933592628005011917083397873282047511394758273947958163051861779633119452093180123149261454290367780074421660188982461961363426089877619676433685780650478466828436208702569180430462717066035901037415195024905071802069028453344880780737334391059854837413653487193511566021941333295611077870909157120631383289752821336683667734579476037321502233308324085601621807539582962108556168789823882839982008702227469013286480205096817887384189154189887136399717719023928474816633843259988022656752048588578478039041856929512466626737843122452255938746912045844105425204345379936387286392113027733875849449444013003488)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [459410260377588336681721355,2109697680940103650995024862732,31436512846421143690765,17282514685516333725197937416347150,18986237071668530625734875648368143,769333375756609400691186921425808648971175998163688977,769333376514938183280772073530915936121879546903305746,769333375979720298516037118134058697578318870759775763,769333376247329240898404595832487316850099208831540756,37340155633507915406870,27747164064665387048471,34831578539479455079960,264782354121709476276444697,259946208121448173377920538,461828407164722774384025115,285340291827831633759870492,20203617472906831516939932925959709,160191284693422927726531352298708737566,154207811155368126830118547035684609567,160190554298890184408625916902555786785,10385831759876785952599403114962466,10142413177599551355144972179086883,1399406600569848072684700275548125302627876,1355841817540865734381935587041538048269861,1045404594313766638322160378827955897507366,20203696703488673520364641367891495,1045415228786829446086997191256831389113896,35049241881443711800614141754646057,85080896432375420562882314982115384874,85080896432375420562882314983457562155,253908023169185266345754480522927447596,143574068497001461475301993630702509613,84415795567515961472821514555293179438,696978715322154376892464543856469834505775,128627310138182612593645093906624390137673543360049,620393787762087935201043542103521454606099839816690817199146999346,33797804233626825137716,2466261898843615327814699458102,83086648750891897923438366452066590265,2466237717670549623838492696124,295005499630151183516180029,1372184677047283867656652486919145144262206,2545513032424336043826134097471,1017742977582198282897980161944188125007675701120409155,20852783340498275064686309718924871,3525783811222792113367361429132,4468072241212071567,301058835699517911549025948,2476177510334555939558418128541,16876708004474027545061297603485343,264781763735840319162916529,32321992601750800539416,270827720116710870238633755,19554233678300153738653375117041507,696981374102704114470388257062384223166310,155536227854777360888154419647360278376,33060384707474399076267,276871759891869938404859833,3109852884902137712962876284858,93911471977828523793493732131549055544485353529276,769333375756680179423506476626209030889521805951672255,696978713942792017952130642326770531475392,6302379014197564342085051399507670442140307763398041313222,1285060426521840917223159052494453521686476,286547594045691218167341005,20852783346543937684947298684772302,577178715886418113692707796806582042566607,276871759909884330202275792,304684285605361614123311057,1355812570954798775365231391833049047637975,11107110618461406951252113435953734097716649944,20447016290455841378974566117941210,2416720116099134423836301500379,276875449258699078823485404,1312281021790073966053013808782759809785823,1633520203991243092319847142150470298935268,259947093583189105867464677,24339961226686310358480019850043368,251482546468226288100483050,3464767862091255378934965712017724419673154605750708887566794720452607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 320696506650195124198830035746730602614876746054171422165259787552119526527405661645111667999270135472724094543641518948552620654880331135462012732950128387716937712264371880178041457561351215548593753490118196666530111561113274601002873557454109416241295442189589274124703489957210104531605105271404462830623871067300564651989613628117626483895233939338587351378540997854802095277896360028475894175725869793016554409796756385508978375573141756296628721940711189520876074224639429083595333832727180157524790340454119499104466417670480112395634994110645382970171402988363603732949294678749386993485416958690602444481383139536556786829563884813507827772157537789533397978295951228696746729184787601833418977604564939938815745141881910240174822671458655625201416094775098232865652652281971103386393881887515694821216165564857904331970165852389611557641783891855794177899711484442772258821933660554389409532987271931864810322855157766484879987284859320965222930759233785107257771738040882757629290787826837592171298930855490814452023721833487582912185635912433154637243102085056565102749706863973882395035239902949066510869476043930515132757278300367491765246155565607747790288743124727621289099911555346533869980314820265339055315673718339369155755748882341392491015332867766774905136319065575763907837821797781859400957468649490532235470782567057731254340185160314960634922323645532776877537451350896794895812180793546610943481216265892087393439698058517051955625190635784678456474481020730376781595697180079366220673658890156651423098438546937998217994468754994388975486273745513403214750772257832979148764017902761410373927454132394516420214821200075534218425245782456586873127985279951129852392822776521121194547817092025642207514058173359132009249087593021890124195792254512360169988667685616369120139536444168652279900404165633105438819777332107852117699692696613850669712236484118313601593790154320713544136673404842950958521429215459629976587932417040156227722280726283642461232704998151760659991084868506647951654701706132102469458814005511544017328610822995318334390738677571063272613961051611496283879983117651423114216493107770580104818060802153834580770782796789416287046693652645173689416138853327322927827916228549948925461016145746553640947595296963951216070854435357860727858397297164293262703714940066771451994547488871774039437905097874170689503844605396534575980323329332842695063561780550453437481978694396636627865621235554424699434686193495165280418654395015797846197161410152287323956646157654369530989424062724268923255478965069554364803277544100593330522939970131143240552084532620447332495874089202974695180736760979403444928592960563457774342824010632961202756562999261313901615236284366992195318198667168324828040942624956369888936142306440309278749287749889301420199089904384314290027289909247283712595100019922892535741212702498539874722809596067681664410175969186100187831674077505460020632969640267507402738480745741148383056009863518615855071039460863661272852461977713913120640798664995811665517475491713789412998536207276353202611144125752091055049805361305951054359101996024479591427778625520992047257870918227632413142402768577435347745565284258253111677)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [276872350151616307126083649,232516193550366591551707993905221565116766477292329078179730030173881981902976,70455412472758985807693058785398694071,24502408619624691962260516243972282,16772011690213524925641199232271284586276331710,2069085621009077348776968584234575009325248,92815524155766011252737735356400508105372667388101,760343313363892000081722630224128610141525158578364621,2416686261896018120989047169325,16876708009309730823519814302212457,6302331123711912283043604813698526169277734638659121881575,696982703573979861394791169946106867524074,151546921076557315087465407751392010731,90989450219106941139921722680560866393247119843820,264781025523790604961161710,229721881895267356502237679,301049538378357577257624048,127827493559367300514911098625030802955928368335144979644313372782371578259945979894473211,1904778086533655233903394569954559400084466522641792168795513353166094951204692479]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2224787546390939856712382876324799841479595562464522376672119108402915640479865690869424805372321572939142616482438792611479538933097371548034547394537291916187481576485768368097955259690046262725493223201405080174220257650063096687317305830889624007091967829649799703286755589117620546520218545962302481018499073299674053133528233213124607337878502527536176291341480708895353611015311536692131635003753282372301845008144318418539838593428159060443452113798373267216423876331920361436308011797027991643049315917171991186783538270911124911932328206839584575537936965242065425149241573597013961841712182412435979611232870489983304871137869224647985410287728379976605941585033477398883326954553900519238609105252459041906137091892922827779792941053391593541965841532484608463793454797872012411920763448971566859410620961059386391232935615180510752211713033060789224490806859338569930850645641505652678588962637972025011076947537156428292581376905300599746500778549430964712678144195718640142161947737188170416715028071583381306562943406385724729544547920318141915827619021845421330091406632514924871569660216419354279739612098684010764792295933670291041402080497686966403897695691539975302746233625904217415379204529464508335110090838718742794249509661112916828534003852795964986482212235699709915527948153508073530504351633709851141910844888713054803155743871649027934698875042524516027340943548933529169720751148829039046657765607121483646421664822379507637000825053822342795888068773041343865187027302633972316793177271620149376035184442748963558793638266709493994909893123323624973951422654925243374886663690500961922964331465237440193953208300246035257800267979525393209627552848156725428979730362929570364083622176207795711517771370293124086021442729837578650137364889535423669579335292774392889361395574851113139752389300509724158186486051986397121076071815348267440478621471939232053303554293671324549877233162452829901539298727774229217274401153128963745680969479190121949847305699014113017974175944129029171109345283178540029240178777069025624571609475996867764642876447257173074235148120342918229174031335703372798157219664261594755505732451402418249583291537176458236961216576224913864725324013107317638968415653492440733955560508596644750567125503550324963298953579551548823010913229459372662821815592852739915311615124716106573215245309963031168651921276779610376005760081144911998021764774322013580674311519647067219071831267026085200452988073696469982781071279886999377343683875141320220144399034285537979321622815413105749444087091665490909251766398005104524991146619961521320327037243076809509280909513002527614705355947523150592547162671655963073813241269435088962987652249055549723362179716945284430419102932158757208927840904150095313494609704988800629108661961062476665271127811096041953971880441009200621588641699730389073301509951662276479820)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9342835202959330963773665225839010761128579193499106058762,28559841361732000181847616044048910,257528946796050266359767581,8563976214690183759764965606263517004880290335,301050276302181319259103795,2386991415660262021921964728893,165507384894864844945265952432606913263,2545513033014703918377827082992,2074446388429281079634323474256231677076214,1143500081296681268200734430683144867527111684697957115,10883809126617787055816977593880102532655620861,769322778442371257611460987202865189964475237110031103,155536227854777360888154402055174234880,167502525002367305317672434099403531011,20527700220892117985382012614091525,85373291807730593356068049417017867971049097861900091798004486,2080014525801965701908995551081076813112079,23041778061239888141703923252994834,305895130246680856574731027,3109852876342722333381017641753,664272391165903886100738620193052010521372,92815345869615722666225907009190956585825083597597,37634672962157171811103,6302367041576151327313722587734273573449150884434701886245,11329998260477418460732841183290361557446304589,222469359995293901565764430,3464761276858046486080003685217623585140285534424510334918394012148647,1875129883051187916502439101511728287466482160160121727584062885045276780068742074,173989272391128336078526195279188609722341701465807332184064443896545202429596409852375905937129987302288291727455004814496801762,159667799348494201117132221131163109048565050274942893883614424278071078927363453100655217505397339832676705184068425595041010109466810721279]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 23773900690136781657355803205194525140142303874650965102315157579011262155163289082097365197483308609103617502451357306744807586830649570909339703911192680030716146557004207346379100264203762075453179882928704591719620809566693212626840979623896670547653834264206101186734922444019802291391729935071138371434815607327226594083310524203043650976997522764884484017556783138580832034329741225824866856613600445526079286946348586224247348473704743388157621025706775927718548639518262391992173230960600086243522201158529152719624924526188856156705997495471375232198129415475790226832434162771267589080868614357009517003141432788383293202658768574208419955802416800493573486128181087431126376259959049211550418951507283348439887827411650271662203785541702198444372287861455970152981809613430092032562704428972334611658199379471815079071933235904886272716068415423563798158928268079671651080435251829406823179562805666856026307334353481214431848683241105356896142353770026061146217651447262609683533275566349401096601697666443805491741220683060732062492170345714119912237446346343674222780249543610222324479533525930135996715367610460621066948218146582424498124069983370211325248939355031402097200878429219608935165769231804589622424632927982540932990520172891979622059290734617132549358359249267337433008880530791487223251426580326373019797070551060830209162566064895079721206348246404752125694917044132532047487177793262873816912485449667200557446362473291217681589845881914637650543105945647662437345318613619586002453247303539052845057155650631580659102064228472667668422552851767786232401759327365380320665909883963175592181967296209598375605864776484005703093629597190052721815468941661664678486908841805210488759279565358482136293784829433181602297940639832410818923964448595835631907374744712490575091422547498779816881560084185551380168541758741400580125587627989952835978469174802143148125507308486600178923983675799431178714445914833030661057195467388264550895849379109160245795950154086254971389644281323385735298586625954693440608893838871316306339165178786146285172395218232306534996993462950934312818996483301431441436142698119121514191644050371256263181348795221834182100356224559268316785245390010445131167849609571030044041847207497342211381672423524622168446045211133728598123420495547021543885537554010090591074244564766328590888201669932949943493834909111684790182027497144337218744105365231802930136523328437186227991662701585052548566787646017810052121428811706928284769252990244051973131809357946301514863386794122144118283293061495922177715447044201380453021580373185161017709003697663454203273232441843952887057955684518589781992035843671617519796238740695967355043318866204134492637040400714679123092065959799498920963184220766650939038484406530333673855924704710598478621507026029396769855732298976168952137736772519576913670018434659611467085732969998427066417093044402356664933548034892)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2436545286334863663238428173379,61149518437970387446862592061469238345,19797741476890780271250157168895050,93911471977828522657649030566292923808063981265996,28383135660396857387261519597234930422956406995317292178935260201333204046,2297893587181972508024955380816,1881881656486462648809960186961,307100218206544119268910162,20690494353107233696700559842616404,180782877922809766273437100696511194197,1388479678179248474685122528962683984684121,27451890065298370503770,307100218206544118195168348,25475964284228668315058909844972637,23041778053986332737620790573933662,2416744297419774144186211935327,305893801810869588326655072,2139382854588404916955612619873,618748283204760743944977408462853621325039173721366730402313741411,305893801954967178574832741,3723878398533872699523302990950,302259497341767516307956839,304682957223349409549296745,37191986864873718850667,11374741344233143026665970424520516869722547310,10304702164989264179208858186851439,232139436386788674066752624,20528274684314352480884928457843826,301049243176385011509765236,20852803126980523401078909984089207,1350403942564537838235371818387785034736760,297423793991242609478182009,2525699947904433569438148830330,3723878398533656513543022617723,160191284247730661151727746355514319998,31583672463447324009599,1921999889103593944290580420603420936676485,20284846164660682256897749648843910,1361292982525135343816984098966796717663367,1361292982525184873510027553890273642751112,165508845267977643415492144741516059792,2456354751309061566943063713062,3733733552221550857218802591077,18499736590530773621099648954541416,31731822944967077963114,379619974628471217819821424,6302385000508270849463404524059972504206549551200817030603,422945898585923194533348555169110719518465281636537652770883151333,169495150051470879206715616602447947243,51227280879324157705025302734867761275501547437283718903899628,15603949490148666829899981727439058681409277415335031870963039998609795294574693754367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 79834284878083810640630499935696812051454683144890549653974243135704623642188598446133056705739973401693101961000529452896943219884989757171856458760808439575723951784953806524937256985622597460362814927860121545734300517359886423259720890362069226028173377831221975712393382623443673653073322254931864028711243353199289531370849999159803518888502345246012958756662661855970260019895779392749765998901407924103247899187877796393084811401336187493483981150925457776789490544067396267659261131283224283408650260467692870677127064477569942941947019513568082352295050961303565882896438304658325693542707436460696394962986380990901597332362060809119453079928016950610642088421212891639590097678944052251173172004404379692641533328301560578340590664123500459736688218597137455605948765527167126576087986913641439454585585749648383037138283610045266783440742984746402500750103378589695333141345050198655785372440229865309062913332934029623141768677149257871657568763982067292203805572636773258599523136526527666849615336759806471962665822627893348037972418720742152913558124050381494755792536603747482595313023309655226724149886643874812801209347085447034027228249345670399339446196350166437915099002177685099159303630927292298617250689339496583548228042703608735075867520609320737573710297980529453473639517919346288300704553937668497163001555061077638704392441860592962522185366469357217311568525356199626163545053700116281094157457939901489232837461922535348824655780702387288245745345860888217266357740422465771299633064642874915458630513979411215499052056703619135042728439278126658630356614293045919346502794216058906542938414256621328693190545561585705984557844834671150713901723945683979354928212452331230838928391519855404259328948155086146633290978622773209271176040363031727469722741001881003732897235440588873288851909309261947671966135514120760232753962939403313779434750746992094992561664607649315685870132756125606736621420368705530969278210350783267134357685880478028636566314848762534122096534577385896694195751106742887919046332052380239533779128462889872890789155382296278861649068232604439598888565153936345765929522358744405404164871908790900221063008562995537702894441229771240791200691820441420812816351391410622400137832112646983471774179834642449921009649087218490100858875593078109262026807325043036714198588123382460760110434065980853561872860324651716903559597089298788092691554540646254226502749867793403875523131773820757399946758553638025072065351349510094454909753377320178431861975062997952897162345701065172537060942168196637274080632908795025766231238322355688161998795360570640649231420177790314733871366713122713560195637578101087020739285601466460343919266011647631613106250514879169856332079218344894579778685219378761293364042756273077887391246342855362643384406817166901506120788965794119021182173941122087578939190697089671928986801198513953384660956538792900605170767099402841101382937045110373992904804372906758977231185893612034888599414418603062740320)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [419654286280940115933173631731898747582434223721605469794109236842,169492148205331934383650076477307758226,6302385000508270849463404524060022077248919665675747632806,5709671415984738177134914958935709228513502892,1328622551013761495000039131164962568808121,304677644092602646525290183,85080734143383199721626390246577940286,1904778989944307991410341595639367354108414300174511273091572308090367974233122815]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 485011436214845840983354458518448545453940949775337368088952416557777779125699343180851748345910283721540282093428112763164322904024865865135412055725928356390250312670715885586342954539115807079520493157649598700312605384524106345749264205493258832728431730907884808073999623510369409051273943183120180837891860556447160685159550102996340114312697272820340411231121724709006279850867510292487879746493584992574339875045818247235585878170315701079027863276120602188473764990500768034465946243571867065596713338003892628345295332618127432292059497814734345112618809652681945472316230096792293235307945459183671420433962873761516067037836743225722647946578887152334550776494972286362597259428805159703101956769260445416875234526016521544545596552177071342425816986486365396783485286040250269693208083607741409987679116739589471159576188623035231962113796705402296986551777146574073073728974109220713133099862665315564825174122896708305247084817797952576027300140056172909632044945531826308363870329717450351944149024516224524489147008544411535936897312441842303687126834388205731322028633550731346064644762428916297731794549006229698799703680210221354688451750940803604072612611305126083669036761617480411448151088108971230473651504680815593178381701024454466885487338508032430977918970080538112629435118630234986833336526806565378302961441644127007502719823457177153315308423746025108575420297301107533208748276000200640456131277859013273319664438852939352249300223655016684622651562054536190096560050426208591273694968034635636425357702133086536238357650672641133094398042618857476108014652850658302713854896441558231831751911130199220593329069766369296020151021298442402267901312321536437345568286023452253800217675688285042770640923538856495025803259783783500932754437773249712249822001408096085427012718844809909765867982529177097445533392024359864473079037035868945519451163510030461694517954704800630071459079485385721676278847395667800647969625631073155394505321784402144290157461168138102170819057958558102712572258687187310547368373170841648480231729308409943196539779692491766584043661161829907879031161636944029835361959275886953239693131970829704746910388011142030033241283237859058645837303329766434981522827620339044829735071990994195821395205800783223137412086142481846042852009710123871352796411927812060232696951326851030693287440628824803066353666803262981727322878145630711358068939872377039574881330758504222563409433851878711785921472621320975561083795666288480573093418619388493054995048127163382715581952149471196494334002087176767928456411304873006626272090123825854599554295946537547173240571551791846446816630938522606272287896520735966407926495200473302269141111761848212341515284099934277602459600690296617830327335984512390309483970194477876173626852)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981374102832860234769138515367879944204,276871612317917347922946062,2476164204180808097878546819087,1350402616338675437877422097699664854394907,10385831803403870842890248682514503,6302385006721080104814438437883665557250346091990968346753,1355848463680686177247943759721893822736518,19797969280834093634738913020618887,175075022477890154059524356946175507933347624154884971534312037833492497352181140270393483,20528175646692177869997095040067724,232137075798055372184135821,769334106507357281428638247565914612329901067456129166,19229834001948184766542715505780881,2387034944959824541289252137110,51629137975060916522983240666920293273885660775408946740373973,15603949493767832415447361434655675713740864896834470841498193581653032188221758286335]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24625521279298757888162372732134189577675862513040482019675502200373107330390174947544963206039544869224195410939482167913802459569802773626496212268791957831063453904464888875494822198494189915001640192738022564261429836960739068723928848511688925006779789221400695279902427797835723633727731766868774358720485245148398516785190044934156679450125282773693345524200577821404209183082526847917044315224799820116446484344005119472899337459573709950355779251458434945614593061161925220381086765150207787123310190229584327386853743150414751475949168024519617206006622100037605523112022810147012442226008041920230732226293573303292466062136925185413641017180098023224031754389766501391895563066459879155286830995926273118063526063355168351538432044325604528079558272079083825628438376677738851180569271910229078784825749018053143272305860275754391996497701341362651709100811905600783795684344351658058710970081063493329731552552189262569762472680838819101345045827221534914324483166430961384958994439925550491271605637131422017730416898360374473063103146605677514919088444732319233270974617862960542561377855444059103865883007362245606326504124520905158371848367432622858387678086093240922014776231397288519291236035751967170926465733831293330094293322255180523268245812351861787943912775702665511842958096253660971342797531418997627587488107972146419768150670476232793673662678682180219499412354575090399891395255000568333788662737424474911951477514577791589507605589308906633510599791337080045724562810969739295339825928788204723416686406818167806470265837370611012109798018387967131582411712197080041560197165847316036516677001233072425252712117787776379225306248893998276014281898070257998797435563829272721909905606806126771625556649524377648628571867965090467621695303833704924299360593262663665756259618497522964862476715643744802753304356896471482746409469910472750019408573485276604569505731265631993706499098285049098534191033638372013598127643771310792211516989767220681623675697967883710531041659148847915572420333257910166047437362392416971373950794852223248192040279674458140940540440597002123448106115138668518425559771745114145582496633718277443309181337543474448993640427859125648125014243021062992052820441322976729356211919745211364136495823923525235769473221156190888418303033827409796250466510090659648132675604933906554571286965323219584037316143624051047798013371324262415029884448217547938624790727173861474308849315289864560396257974745601798662828710416802027413922012101895430809202971045456455973787096643334030986223612690760509839614612884875176667653137118692634076875825662265453837395104602857178501949058226605110062621855419208052790667134648978164957939591081817130088289238806808471273727201291111825873342974413500700280990274929594846656446093501491331585311751493805017487646710479042385712941)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33945342142024709745264,31140950614475461438128,10973240797101630572086985925557503430237104819,93912854950745110769308796068974814712028066753271,34535710009978527066910,232139142680068361895062329,299844891680778949317241658,6302385006721303286496977620473664979263293224770188782412,2476177509301538271429878000462,163514598081719703039046286329964931919,28383418767816065011286367964687516316760172341777922341539645663183022991,422945898291684050687276311216262116161880447130201439049240980372,1904778991159338943508138131216421213353042015282157184726325815851628459776191433,422945898291684058725758345770272639440978793527170827585936337892,2572473292880660386179933564245223348412637595042158228668133068938058543561890750686329341224673329988692974499977505776,28162522439863056139314888651108025339082805841430173476912019112720346111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 399248291848786387031516208848017086402461840643665906291782528418905159320094153203866560430536240730511142617121174648565344849917916741595753172940021658588786119790860082795455417193925714792038510302916687384025351971341603591160966802436958243256492088145235107067666710704305390223144552113070457846411565032900418225496708050671800114416008897882965488962028810553984129852534921161619485476297992292450802402510209547943599203394653169532058875022752324000311161248452462598661701480107940996582991931603302263421469466758703197813475696595659081708767679031061630313923245445102018613533396521879738246005351566942189221281739965378605472191246638831065408978155680572534034902455212754644867956897006245947646101024583377929958086339015254223580543744687303954905510338045078065148796250626449176474557346549424501551711614111737363111913802944929829462215445178021129649117455051130307937403794928712690751894566041055604159647978817534978077268602422498866012736234271375142652223969753029060692655456758524268715407399835625012569429646485593406770146261052750610809859683606406029518537252957376621422774361629338440287085809273124231971531562587231100154282874300399635175593533766595634450951098119427875390647933678694514522981522043303137741354128946543929765263280282547017590340699492691450787135034848846294909775420755716370093915978899559550816800998234009315617021763123310336622721394825845700711830963498452182642147177029429789696822214179693132171918029600168396279783613588764943771672877005267754400523865461886206862547330364525493135373274319713011737869225500248108236081764773823398962383882485632571288554408724012567221297088406885769672554844469323672638138462064261524186041397189217382298431630440693175441939305688491192004083391675355652563942429251708128772025100144318929140355796403302620362958851825866100023654374206024196672795124766307761566071895286291022702651066429442772587586474151633258203174220895892238993679408271786292955611010110377767687487818665411406830604313149695267425293233799072113384876860062607729504348224417002325487035216553760273132580908581483727354985049342904600395283698384558419557357885355938982282111149463669206914279333272637918761809840192474356207635475107945231499801665628110070244348437859881827217779695038947209949285670199024914211226623795148183871424629036835451808234957312797607113106443947500023416039811079041697910139182069842003726893232833196305066049890314950846319181961199409324405861408214223715384977171954035727501366478912997657956553815810851351836993440568070802529130881361061505129738010092008375014059508816260088704209446545037619008097654487664982830014777268408661733707460865985496455943540522586993157413617244220597668968853006842313333322760012382116164811898715947899968310693415728011461234966039670353789337721916644917416033173940224724)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302385006721080104817097056134512218209517097689539325045,92085665562964318677784267165377891238166251089021,754365772291803698608409301067929174284352311608126591,92085665562956343309443127418512067916218795732157,252571494337839955330280902384207965374,6302385006721704699910551171690212622192200895277296430298,6302385006721080273600474443507234206666573022246837595355,23285474029140240721545706242747615,19960278077684648135623458087251168,1219710258334838891068355997659837873007843,279289906697023172663291109,3723878399419406447471489756390,696982703574227463913890872693261050293479,422944693210810380726040521415960883009160460372178900272411585773,30992789678531565876401078630067440,10304702164989264791711600574508276,4103816290599479792122311665905450514641464568,696978715322273208254870365990496103869691,3773396000990821726650061565180,2416734624242149623488997403904,257527913670269359289576729,27585225986601521151314490605481242,696981373615817339209939120385329359105309,305892915628477941418536222,85080734143383199721572292067951684895,379621450331966111025311012,11463966105092265795727098325864377336633240870,20527700220891970375387434463538471,2525623776427347999349089086762,33502710378242754948395,256944621485904616724508006080636195237247300635317553365129894343765932944692,2693854246192123169167184014648,769333375979720298516036949721013534937643122024164665,3109858921119466405711731141946,276871021986040802896424253,696981374102832860234769138482382531112254,37634745028553745444159,93911471977828522657649030566292833718479247813952,277154422952923298767151708064971566403,2931641501136716870587984915780,32026394321216353250629,2842427609877344791826313260358,276872350151616285113724231,232141652212138812049337672,232140471224095774313164105,19148496369051549390270145211280714,304677644146900954252750155,304677644146914148392283468,30107896884559181425997,19148496369051549282183754154388814,275659882268902548737273167,34535439787401395219792,34535655960183509003601,19148496354543554003092665999437138,291379459914890260707159379,232140471224161745010830676,232138700336730668893875541,291386101679608872731815254,291379459914943037265292631,291379459914956231404825944,284125905177403645358386521,286543756852648506587229530,291386101247263308504247643,291386101787695263788707164,305886569966517757754617181,232141652031959642582429022,232141651923820474967403871,232141651923873251525537120,232141651815734083910511969,232141356848038860350172514,232141356775963674126200163,232139585888532598009245028,769333376514938183280771905117870773481203798167694693,247858129832294062021291366,232135158129456981734731111,232138700336664698196209000,276872349863381510915501417,166172485690399667443894345171471871339,19148496367843361548555433010408812,475136182460442759760326001,470300479181984243061501298,484807589017359793157975411,479971885738901276459150708,158193710270875548176653072965379173749,34535601934582582521209,2268138293327772738289067765115,18580588900150483408262286074588540,160191284663678515975019053803954941309,19878663114784633073274879135329662,20284311306857666481753824161049983,4050771934844069234673156009345,232140471224124361615486338,20203181667233543648580061000772995,479971885738956260898909572,19797533475160657814053705651465605,34978161645170424458631,165507384894864844945265943636241460618,19797741476888418943878138688875915,167502525002367304874716382547309669773,232135009168210983774367118,10973240797101630572086985925539460442811182479,27451890063097732705680,15578742756372318553752058379775377,36602159508052907961747,20852832871399801743476239965891988,1399389981893179535858867271890501994818972,24339485793635942417332294083849630,3109777922941762106782305299871,295009336624980509334482338,20528215254728510756178784722496934,15577900838654786720336648629005735,493270070439323704448003496,473927257325489637652704681,479971886423562783526235562,470300479866645750128586155,493270070511390095652695468,478762960676014545556221357,489643293052546208128576942,475136183217170658032102831,15577940457572337426774320805457328,127614488228418078286394785477276642737,15577940472081513693895267054529970,15577900837447484358381668963331508,127616029879760787607634872989960809909,1065633463011266193284556660402461023484152852896689590,127614488228443470303939665923268062647,127612865457386420790940138070851333560,127614163670250338012240014369685286329,127616192158830149749253019072460205499,127615705321573701272928588130626448829,4040868419843187223391062994366,127614975214273275823504801724095737279,127614487970920505485937615154801192384,1272161182876387139500201484814552190291458146564484546,127613190015554162245758587489891790275,4708209471833479859177442830055421983101210354337576529349,34535439787402737397190,51629137924163754977226510321897174609705502248400465603505625,304677641894839427003231706,422945897972924978187216051950182649386917942774561132312557170160,15603949493768053042133058024175834543206470170887046725361806175128441682876290739709,170825270790201887323359796866580131327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1141158742491148759922110137823438758543764503750784149223303640246282400165388660713278459001147681963119436598359257203199661759293037702701943815217417326022109562202552560777334110484495821516597823131937443909465106346492490407908801358493812174587357135508164096727198075747599579384518947837290988142891265477509553151031467548866019716203362543015447695698877582343337042930848528403394303619942594602899569896072523255670053379134804406634743435316622747854672125508296760597886495145634945024464095961704882212160817694213385037676385075036479180464996429461363565501684493831007972562525757354565084254512987775778285578234852367487186400777782915223276632570883354307252458853548307564165465497049174672514514382521767773181537348430528422214918708787396197924919038792039909426230693126691556528465066080502578911755351605950612241495354011557555664469750456379764923994122368018553757664756839020833493864260469381238432128831459054364317550479642950862434972157317064178552648675114647822657069190721747795815295016649183190711389126777653626206599025618022324212666764147591030316526750240966822249683980550681542932820657250038726284744299096295559654765368583002699539380264227561361908722297937422162515838697758648168764429899307774374798738300487015703181155915307662451438615476840210348890877163842942759281627160983456672011142213521710827701204497823620265669142314445646187003871381358439765441249532076690779761092789485138789602106339900992049836820897157237559850226127961787507755430841419536635726373412082302079373357814475795060452668272747439654647675631135866542257651508399445592160049358778755316983309066992294492923402557343439569096715673555106311983796587086394862379761936443563287387345164281948896067136749392137285989684418063199073825402901647234926457807759196369626116104191405531226281154744734503747112541769185866636540829874486865922777442399625189321369731035872509326879327706625334687946994750398798034833020817607214036221313102369389019626589395312087305540453765299360015771866271696234114092523374561086529913251696789679474318854939818712656447705396311037911330181647152226718017763107138137206150184021956185342997327024389345039383441223289874829591751128151508957424082761862099460355876318978132541347133248346676074541715159092173146323810690419375058423159434544650831115654825821041777167375876501847997132828993672501502198253530793629490700310428928928208093896013800102484899833153871500414353874652097069998971537534496750641257180368833570251400495530813851379038377272148569235915375904111038338369408957991651307111759633926567898964291986748685093003537982692227998963520046142600380836452116024648474552695714637262852892634626690277132093548533441953170945674082837122761772040795504634425946423261988886058070784654907113582182931494267945448010506252453202478111577176580333739961375166014848434018625783362093845836247095242578240729800955668100366649481739411346961081892022593506765559112238646986434072898865714959044725502071342453869135671788129176647016087875239756666664823521528087332636092374555581945782843036560519377824294220919765393848253325083126490890391505276005774734245653796735916500329241050622414413770956255053970510350705064655426255012240139911461151115807290125189212863399143328956368941623791688391227181404091977510280531543674352087396634539366716464500523593210425116056)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [152215023827184312238058231641702215209,1383075042016412920180415109650096919064110,6302364048420798095418570353777651509504826706139391373006,229722915021074664740662992,769322778442393051635708454416772993189733869051359102,20528284587834667214339868825661313,696982702843813119293798148591810379394946,3109777922941762106782305398659,127614163769315770942289491918337093508,3733773453414660228882807435145,162184639830034396645680959728705974155,441286260267961041140330380,3464721778320697848896280814423641726566803734099774381807730044743569,1045427857994331760828421415919029540433810,1377629194755591236724185251129220162793364,295012731564574978445979541,19797810808792143628950065310085014,37340443892466804993944,1045414564497419437977711196818509964849050,77103905656923706592079835640368344989,127614488228438632829233309186500210590,4576211425201860513,2436557382677474330521583988644,9367187478373854858787035339866325446161912211844552404901,270827720638989863851306919,297422908529495077502529449,154206026224086379454813632982305615787,93912587298241928756450210421492854818925686304694,19554560545250427611723574437490615,3783299521305050683868794793912,24339961197672090489566135589973945,24339891873029890508270741239017402,1045417888541123042958391472658743220514747,2317687327707719158852453019622,93912587281897078815740732526110871091789004681194,20203181662396659382159870426492907,2466208699022633340168654434286,19797889998264751588655474400473071,36749175161640532422641,19797533476369583633666135802916850,2436561008569273250905637695476,1355848464654370616631996584422839631523830,15421802052135911053166024755827044692827590721317709058995719615355957416620636254207]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 935847375244902413728364389047165929791274019882008767213543518201363084135136442857733202089264191239418645008253628050806398930674732518783336431156458112473917945743963162334312067750908974998733251204351611871431415827925542640173541369060049707612472274803447022731584467496150244577808095805506440062107583953276347534947127641425008221082455418569500016338144011405846446212623177689872511956124815909201337649240629100203421854852110282091175679567925077557442306318056748691621560192009333815293779380731609417211748360376384942408176399248054997099339074551039844199286060390539239732789876234524594806500708408587294731439928308259709820743759572386761892875636150009550212503952706981295790702741819068239342793018960732463305339642345439175696967295220556312516051758169563375190223064450951893191922919974751524290938624632815041920951511736154987351746420410480342058448068223767794167008506549878725863666937145088064930702214330434923343296767398351428133283053099750405269482233242020231274537816006667147936206238897196106846712043110273981342508474786151357812317603259712908054757068259375686121064416878881149830119395962117859502568554033571696580157001980609865477054903817911218105257223533278154598344514277252838219210972075549176060649160559076636028777087964945274050408839007071400876985290801898634597636420151469839787270284992858949097448717979110462199309149899014048053169690288279978239077934125472637953344255845482070616187016574031422916787250632756729348496701443422057171461010972714479128244664810022590477352806051455845954050670058198952135857098638431078784971831248719495813828273838565282696827526932086184041615884782080803584247906683917248953722939209585664756004387746681125934651751632005727754952506555637955184725357615083365110190908102809471713117476805267926669636437737605202172491973977210940702801803245358309429309301322465432407668788821600439543748630773569500694287391792910939741372983214172063590525530122486565085867749980950400678912612737731857948422890637693080066736827643677656946827092192649959481726729488620970505731972806561201305656333143942437470678776603763212026040678635033694630503937756878438799355805607383404381604028456974149599363778956437969093341076645207618964267196214416930081966380625794392949003645441701434038273358410296176416804153589862903871762915039207144319587377520152161598214775602817848570383264398750969363060562725059126801353893345234250715381984803045106542757839003203362864414775261433212746286295868565791704122764171994327144940086243838367345440380609109522240983984839775304817887969064539826902380062345585239287065067002084756866889337400288632059328350311404330962598520326761052161114458914735892746066431853921034736015180880917263522264477430028236538138602617550739299553013763562606828221262495141815322050193617144543874456811646413806657403901855957591651070620988206346657820886723683230887352333180705588641576805)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36749337333016076431394,2387027691404438459362821812259,33797732176031713472548,31879811257309774589989,308303683645916501410689063,284125610047548080298373160,379611415068972046080716842,2505892905800091855576773013548,2505867515848834523959157993518,28383230043253283019307360700238405938858359783686339270216830631260631087,20203538195173783657722684865163312,1219699623861904832696300784993912408256561,20203181670861059013253103628595250,85080409416844726540150763723418021939,164842852383184686497463024529152028724,1339506933239945138193621799231560516808757,6302292200999905326001590379277045750461226939435445039166,2387036148129485328607315800127,4248752881947676631532667875392,1285061754857133350783461382845347801739332,19554560545250427611752161739812941,2505894113692605609086530793550,305892030635161947978444880,3783299521305122719464814522450,10298944755892027024390462344463078662404712741982819201110,85080896194686101006411829217623584857,305895129976414305964142682,84415795418963151149918903067333931099,341072270832590861396923851125686662556960699714515897178822827532880408522850,64474454428924465145944010310200111206,327647233224185898717950055,30505942512520507678364206554198121,166173459632324532087068606813110808683,36602375933722696134765,2416750341606096287780224249967,34535655960184314310768,19311171596153290128352622249685107,156867484329234935945426469988495011959,33945864616762796945532,270827720044578493034311825,276872350151616307126087829,17525873885363507408488817056034966,232140471296223759107633306,36454369591613561254044,1344956104625837779764240992115897153892518,4129915476241084129444900548777,298638475717465376836858027,305893801954967178574835888,2387028900330870629520073470131,23041778044314926414897535674626228,34536232493511633547480,232140471224124361615487195,291386101481450489127514335,278084375564744252951900384,1219719562930948034764309080835206035484900,301058098604442271745061095,2278051485786518513479669788904,305893211515041631793328361,301056475002731210129551597,2268138293327826854052363645167,297428516934256602317959409,160187552195221026231001738207953957108,2139382857244736059171473207541,422945496140238416756576893335858792188254424964912696482119725372,18199346457978675579520060051581749399906169149,574732601542172836363573206123508304773011748571197759,18580588895314337353836856132776256,70159126324348779324917061170803514358843705176386,696981374102783342633197795423546388787523,162184964378319172772299240758690459978,152214456147506048331223300772145934670,295013469470373315278418256,10750244246118282175332815999264336001076572505,162185370066125327062785836501350494557,769322778442371272234510710992879106783310968754450784,36749301304219056877921,301056917940763960295829859,20528155833606477321852210735231332,1901694740268315196471377932646,301056475002685020172202343,1546383989033822052504971085845940027142505,19797533475160657814014123232866668,270832296386564773354942829,307103760558005563345088878,3367343201196612523255367610737,291386101679666081696854387,32470161148235592413557,19554580365589830831756183861211515,17525953113524102995263365086458236,422939670205163311632846779107771279342617566325928645060328993149,2268163681507980588435929837954,297423793991242603572081027,142243623378374543142021697936866423172,19148892559436278196900187464544647,257529536695482281176871305,1143455502731183456435861761287048111644763196685431196,15416493386689754228425211498803613,1125496570611628648286926664311391992132230539496272286,22068024277871707647563658317738400,28337495925805704819106,10385851581424229206165167360881062,275667556979220712499294634,2466208699613433593268043919787,19797533475160510240076926719242670,20203548128918571596725906988609968,7356553320717899165672511295108753060225588050352497668530,152214456147506049216739146477110047167,23042055352555132662802367977927104,83083646369913287366921568327295611332,422945697694147733506066746176747294777698406883370795523900355014,85080734083962072817891212690069270985,285340734747882974793609674,127614163670260012812997849763612897739,850126276729398003873919103618080718301045110111351246,11463938865883667544629782081211584046163440080,30108059047133531517393,10385831768342660890769587916550613,2268138293475400806665931469273,10973213573183211160505448235529470361869496804,6302382017585882362294930942064118006173742818551718130149,16876945707096785960011804034150886,1350381345688569809249090585069086472712681,19554540751509311605379132490265066,160186253972428196825429833474640065005,37340732067866298298862,84416120086082918526285916394553651698,257529537037775644066329075,10304702164989707567612562447839733,1219699624348603412049032042979704496435702,11329998260472874388780510954225374104606519800,162183341567628693137008206865257902586,310731571484877536777744891,18661797771563159716468668592304637,11329998260472630999873733156728510878197985791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1146885991110075111410571423484508287599626172026514785903079459646571153711685312966179884162959876684024943660280318616780852591525910600504449576905243385164744102647610467059792889316280616076479358440337846297069734251848819974597677515857609837268073203623066522270701927193980306199342334253634746437758807129655020738124201080028371087632971937094893666101805056290207539304759413848021834947866226224939997465227300398715634380108440710084310966036864952897411281597340309446457101467861215292679956265563240470912423107149629320289606432294214200430039727902833531075238349727435947525774494945045627673292425362690295933969304895986831885921471736393113958261273425613657545904407608232985499376063436317427942861702094056343071764602512233714934782790343151980608100660869739951656534963767373081197680418394780078862659525519535130135384751607576380131521104112343155674970501160221771194339910284633925858594577346909872402596419782228756554626634693849155805688686562149577041333498502665521993254705605406131164088083394989191405971255475073046766493258399884079105089301462782188883352836819410074146048539809883470868786260528215062343288890450416801103699852242126971504867001949852543022354099415154824105107313682302356699486853853531606738520776620787142152867615615934439489287205304601368022469745123717764868031270232520413664450247079839608543712473636979735049866386656405759758262438305743316467082291792044124480945786929349635836722036447968765577807022008426987269947936642011602418353504438149986710462657701503254621148753489073567205541057788049493618274029447839200261885884116948984250207746480524404688526615219526182679010228901382484797035763679107168781442318625330763105057587764509140439411261716604098120952364937063150179442268619393293751343752158602264231567356977902900840558801428285860303629667535130468965508234959592081716100301187388403675345593510451970894488233998345627932277609378657213417514951273926471845599126155845929565927913725864485535890430932133996776954732057565160491149396296937877665481080245709102236251599057119364470777773873620011116491325596241072726843813291121270807339117276964213395250101991213921812157091460392311691770258262479094671118562744761286964474625105064549565379547356562408528006882082116012482682162388530278196059736821073394337815173699912824314716392917004581621941646996534210792296770733584022615660279244455126120508893902406788100446019591533881750032462719249503958070105880265027134233058658911706298823193030600382378083822485344833776852073743553553785539787402437922185087203872683859756808214125438027938643987401185092356791592887297976261222828807928135683396734086272442391289137580411958195069139874834329565136296895749176981758993068177192459654700466712971000508299252609969436258413015874058847835193212548152893709383745312166742285069145949915048795608746129471998335792194073993254525697813820698701976379515882256258566962972574607507026948367327515158944062486081531878928534773213345344582038465879338152225254045508132311643053990126805344986076919708099187071674026415604577051626980363090850780467060791939379127337115109212925832350470137509697695521827781663806810884272715086186121084970708997314292484273642179385110789911063212278188667912873222297263521386788027483052479784190724614932310109965048217885200521063609423890591539072542483141492257711682151381010722942917132035226697898336247753479969368)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1383075040069103486712565381982068866462211,28558900489821015503961362915045893,85080896432379053391773967959612076552,1219699624023916409071173391831347541881356,1267801728500530117955602395661,85080734083962077393206224299293127184,1143455502731183454441776556984396787501333103565582866,696981374021673524558879597248357961183765,19797969284462789176591503024599574,162184964348604982542873693709627175454,132938378350958520846643255107402084897,1901694739825431200318865027618,252695752418821783437718052,310728323831066863507354149,310728324137344623517381158,310729210013405725803426343,310729209581060161575858728,310729210085463319841354281,310728914126877222213005866,19311191453972050033440985976943147,232139880567951265929507372,286549217142820971910410797,232139881000296830157074990,232139881108383221213966895,301056917940715560309371440,308311357635548745169908273,308311358410205264472977970,305893211623070826770739763,301056917976744357328335412,308311358338147670435050037,281713809678976314161246774,93912765595280592770404087003188874159219303952951,310731571556935130815672888,310728914433154982223032889,305893211514984435713847866,310731276336972357424919099,288967363930093960963306044,288967954225904319668957757,301056917436312402043875902,281713514026667976542925375,252695162123011424732066368,288967659384281298372670017,310729209274782401565831746,232139881108455801866957379,20528096412485771998985362654376517,1399410589633207689896656520353733568115270,133602992210154540225401325360999576135,3464744823821930494001930675973435424788787277090079968379851879920201,310731571484877536777744970,310731571484877536777744971,19148862845247819802993957906952780,1399406601624681979284800350794782821331533,2287990064949570415098832368206,769334106730538963967820837565336625277033846676566607,769334106507357284087256498412575571500906766027108945,769334107131952377541372054112979554184704353784214098,163513867845643279289433262674984055379,310731571484877536777744980,158193710270861039590789947752322183765,286547593829342485469868630,305893211316826052109546071,1344948127959670002509864687452363266470491,18986494609140310564958221551809116,127620736111931769593753142673377604190,286549217611371267902943842,301056917670499582667141731,8564444503049142542652502045472727316134113892,18824344281917986357102609252233830,154206026224077914612532754993582060135,281713514260855157166191209,93912854798261386892926416906824642837625361576667,1339504273648158446061820042954887212839644,152214131628957227231124483407156884194,18824344281914887105900260024660713,11151712112845908795969853706225105007651336939,1377629193944324574019393335592407053382382,305893210848275765781345008,2786653352152237811835428209155399881419587257287531673204966062521189088789181178,154206026283515965592424922625614033667,168166003551806618102224556334434497284,162184964378319172034213272031303054087,162183098000440417124458964003361665802,1328619228187190665770298213200332681392909,297422760919493896913400591,10973213573183211160505449563749071470517564182,939920938442209291912350044526231836372641509143622425,132938378350958520847093678841813545757,1257811248875900495148963565288262188020512,22717140643576434645281518821978914,11330020038545655670500211835498108899581408036,499305107032317927720137512,4090307436956430621619302413098,3109858921414632362676747088683,33832327020620519869034866661995308,168166327941598793898517308949661758260,769331914254901285074260753818579746698604836413158240,769331914254901285074260753818579746860758615207097245,6302367043404455670689994028701546882197072663347951743922,2278040604716272238664222847923,422944692793911720636801006714498501749163957144523834001030296531,754366137488768958120798682134867766405537182145360862,28383337869874910827085079310525371297056798756099117549376446495957365748,166837911370948624619258243014740423670,754357002568181615677845284136540463339997927293563899,414717572232281184246858908509046135616988938644580298347832062975]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 24682796469342474737293300384227146988573596121380732616010793206916547679050345190828567248086344942853355979241255923413523317249787568294613160994306062506105878053419397736864121517184884134914855248025456799045126969254904808977088732352857055297889149787879969423426834342279964233229567148069377570096817217468038922046545340235301317538266645868136717802907066731657762542494696154084415728498921904843865926905553431466895555397704340960248486556013631336746099258104759797832001110805912750508482207053318661205818139626140665152306894416360618562601047315260579486108882617858006509670682596741966162635929500459218507911752242247893540658475231347937904546657045410113155305393376736731384645231192929106453750933537472105459666021203721599685959086232458329071280144147329925193256590405870783166161905352717688539276709155123478409804656834484167716263018211740735365690638002151412501374941610440065965806490578558767296851500138223476112795835102140648792717016026625797357118087733742963566555489242601034458008382260683296281745092589158946008478625852761501166968472245838100705858111357007451135038759276995690537041845945835115874129714867249228015126918599523214340685165482105638879424224477336753692238970008261350851128183752825307132552802012796837154178434631533910062827802249585256885378178889210526004433064884422737508323862835700090211459170723971431946815649308985874429321743986708695073685124445059363132020310707228052876077443271798384769656477480359985929278358552240932747213197587803088938625628020688828878167132152207362532058653100984501940908129117575147301504310384420779440201960775203123037155549945913413562764308673163624177820915071331548773396549334172510048083117233211028591195960016800208953959075480184081452929385716053283150143590330136570810338986986389984947190665515357485478636020533625097394227695300855934166508393702239563565677299961569237691745589540337412356347609077310851595943887867373697296705024974839606213435714412609092171124083400647875936701283104766396371283597479309092359519305176650709267570272292791280629480704260569757770340763814054840384882230749622480395080538978298546428906290838837336289132910332859554617080066429322501312005386669109529914287858858674351835305002119800855715722978744715437660902628991187855030318145153487224245416303647209392668292355064261836400816948234115906532267950405820603455433605832848315881477413648141201245156581832064540848269307583397468620058267043900580975517739972591360553040097449962055343833833227096895063371516743108406457890731711142106674849911756000456932689222131915870545593103569270727248728871398322404181990886795600387748205151451900931425852581838766650323956573954600594250113591298884837119500480194457154760255547618538533944969129944534212992915887301241545505063315495485425111829695501090453990542553046054813294171506849564361572723946167100456372683043545874912378280633080316281080543175192560087118147282908519261605531032544340073825013618413769224234963137857040069434909067068897135352234199460442357767706827501633335522393488421852792035483159296852023130197412714199662247915388821976814993853662986751583966275921570820210092279986679189028697627319890928789214502769761411109332297357436161362045)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [18580935525779334989997342729712762,769331914478082967613118993677388495559636808371188911,769331914255037404002717617154123414877120835271701930,769331914254901285074260753818579746698613635458971120,6302367041576151343663228964159459309318149272095844906491,210650096543923273939209289822310471098024270624877902693334300159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 649217301534384031686605198097190675521229003747589456271915595244012763243856593698086832748730404190132096591569333457079925055280866021073282636687839058632763498928828416655173422020357863472834707575283495997906304367594409590329201774745577008006177575369882204722034917963789968627668060082882233204196826800538047811826311972997031651359151522333265457412661411458411243082426251676897227602089528353407625625095777044960117129387521964977570862295690805551825500985334364352044519388944294336776716658707775626484242459126029584142629765896260522974881378648979820445177481355016435957374790409670018933248140042359892125184978289551067142927285362754487671926690955523737222857964343246472223430816435625928903315426519363702700123417756302370753821164819924917149816304034946691030926068983589422520497983557691980887720336999824763302660410083438561623698201012310370989726580771966549118628871957502499541993568709696505394613295271223775166870296946531671872094591631035627965682814291630196486943729654738419665128395377530369854792551684160481314771066768160557310175275662285149867780586299247617852145932082093059955993646016302091981265804670169375089932451798298648116553870213128079148186943060428926062633167107083461357178947194365628258738979710726303132076315578945985003636915914732519262269339109809750673423407447910250125691263443050574156064673687599401874924362303993487314487224909832372580326854901042437659992538667840362342826061339564339485622192420453606774618934205988140079076827009967285662508664197051860812313593789687201426936441179069620115496867850047159941129889764054670996698893983321514231012341946974394958788795720256640878506709100207256727041037666675084844941437294552922497301511458713474593774220564974847188265100826424567723677490107806736333779018626179857860479811158180766529725138735768344495398491173245875947173620484676703325508540672356368874709738808407735131107424060847714580170803863945256133833176773070676740519711556623399086970347334748314818402076288996181407851539069730680846917977431418530384639354310518703860676589796203507173594279278013037767061233459301136830601515581601175155377531355127552356551108709743841580144380613657558211399841651749019957655022871375582160151190688273705968788899356438837641871997532960444210370714025755490378513562422214195746897775758984673301984973648056430572023326502874354078854936536846948102477807081551398634124692284105350628728359953362802610359807962893733570970364234265157205281068721885526258148289726614649717226301309683094139398444601151669910609254740405116112708723525219701485012076955571434076074269182336764684654648572597342051785561612124368169411208641358896539505960151426552226171298453685120819730353204490251271335761209779557100427000321145870688993901)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912587189319004525666595925119597985669535675944,232140471170096582067500585,92451130273292455971986576570855997440861612815915,163511271310933197108482555917449049646,8564145013355478223298180257337444841858020911,769334106507460733250195050949579060632204423828780739,769334106507466177768065785964994474625923332120164303,3464772800613820577242388663429089729381444336803377183330467736107007]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 781565022568410600224319076781258800369563771497350476689621603504628247195725189487460700593559594414584417070280849103797782684592678636948940183917615511460615810704685493700092604064680280882125508526917213823408536907177089939713453410198384177737375992821556909947965903705539192306222743299921793823072687509463228558487742696839413831913558815044919524263501184479383104356605800842162934782771530150514840178773721977831136973535780470255550608656928400387499391131636471082907542237858187702027060526395601223293545260254516266022265442556982469573107143928436634213193723729402409308191461811765868030254651136756364887010918419428438338185769967228433318929327115623810338901368352552421186711854892372001627623265795500426587380073748725359509135670573557639293706302831767776839487280834293077544925403024812550039730396121266117154311116909498194244595133955121504725251208076107043354836424259121001681482315602909527105164791422977191583364364003891800752316261770558569444778771976748020527816681494847072554219095429019725665931751241266687266500599727383120081422829949602037699728686172016867862974036935170252014217207632546580204290707313353451979275298083243227591518746437701615771457330748501760909662853965869533445414086026634127184050246834704609322812273380479731967685024793209799224868298984327887233551019407459054983316436248744939660660372984642371128334146374061219256855312609652876192398854989406926038613449644030366131551806613284226774859869225544291972542297739599235104919198942207063205325794463339112660539318433769979557568538912894960883870164629883936815723574513630389392541386421803638792496214881935337782795370785950856075962519900113754285588585574417606879728574611506681067705039639397046734663773598974418844323259321959039044350075770395328722723899954297460290229850432139435234561094741725552085384924433957182826875049382773684483358985080575694713379074127491188227194966773578871492919365881520956791832961272732059948404694360240590795290972007882042838035022324903492615710894166285596795342185056916366072932180310603611144973227920168160210173040037775632597124651105181741079086524801415892102988604180572383671451465981139238087145766279916394092474730387099296365260515724482643214217999206185687674176259245799697200148209098685914333424022924908397460030151768971313343213790397343886936252282165605209668847930887543025703733558717939059355414734281190291184201027396155795241994230970328133038853115208573768855296811625139396975125569554189719958117287552455983607457475123723514489690913481591824387501054070661043046614315007457374385099839002083955861047898964917936985969525305115324945637195983239147984260008317605004374770285426307964187044874017123652753494446429754511855643903409706958829637446897509250444565342517199504)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93911471977831183060751939280644242551023145498629,93911471977828522413963009713044405469119685507078,127615948779841398785975088802353395719,10973213565207843185792327106091490842817607689,232513542619173383679462132003298982972872679759047710230553120951099473049613,158858324229139417008033416048947935258,168167139396458611053819938841993164827,6302292200999905462145111744404156510761971468723674855453,6302292200999905326017539897806473605798174333781207332916,19797533476369436059691555893950520,33650320221073265670255,20041358196077470579637541043976305,93911471977831183060781686109361680116495965665394,11285424011281255807924066425695371925024422009,1904777179699129636936590850149091915243093825336002400567457669251586733577779341,20528284579369824915449679538305166,139587412267661287622159964683000001593496740640911,3464721778320697848896281215945951639058701622173444446854272294762670,422944491902136251570501792816915987228686607192302324132449237199,10973213573848230895724080770894039241407346900,467374119384181164643076469924328230992822208213539465721622706450,3464731658781135715535028255724612920562440172008901949382935933008321,93911471977828522657649069259002827301291606063602,127620005004225864494206069349902596595,345601694155983574830459211117823998755323562969727318366730800453664272988671]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 825942560036251525637079219040031574765848829589814915003376104776706814568645831791101861121759082414230838314177986888415398860571080343861320799710709685803821300386143819817813898344490068607726879793243369835884487848794235505852141258292642209578549821600308730540682521897082253539858399461740292564174989541652583708952008641248880218426426797175690700979519400019922387117277062797289436457591939770694993474442090127919910282512484266958836745362611280269896336762936555359566293755160833962613118384766876985611178551277862310583978926944243456520122697968832600322003325714095748203145009983988564280488229480760451747644138643410198056914797941453568434315847919967596400496015331727062074324774465425673708189144103088718101284335632715065257101249824671542873856739132475079135403767399082733609927451336302661093985162966605431473511222143923307623389823778909096134540072661835636670607967659028330656391591151986772102920467982661032676931191556709178901976426491913005348964918935866361921394059631727068178352159310422570764119189827973019942657061405262094911349756978109286044423180675074443718390556421124423923887036564051474567586875369570898644634764298831482906052189356827484507672601803313495348471981580862947618619461039251396973590969250601618363455944869781182680914451089031508766060114772578805476775634977820170352149874238608812168864318580690299860530055880105385155241057199007036002504242066587566965421517586936082669810905415767642541228384087067011017154008377145495105869052220534805835211148348661953122781247326819391924532122502777190164631512504192672726206463966589677644118991324905516989497828384505982844265164393410079447684802458036075294684522341919313249362529498624184890844552686041899849501610825397524707276538847920875634052156932559511730196503188624732805603536340194853824147299350513041065755080232833943795059201742474851315629713263991527957524907353797760837651157203821457477213526728794437451666495487270102518015015267860791549911978334256834971825202331917778296332534455112689931090983293925670615356868600057576008121566359685386671750552800631399087588106354204599643308679915455913168735253263165933866604511674664522444837008255417741987579217819779314554307344423723695968443394921426738259345962064269539099377854887206716280426909563894263087755726454083658168924207628537533525979022018525122255030864871004794339849560966271655746523800699853840347871744455647570496679258016355688556244343965150621016257305510532583109336799223307209182346232399116358863080115677161946501960790275210901983981372879451619063184778679839298135479678532232418721073197692738319455991303017663674162283031999902508568175453949315922310379830072129849358047652510125088979076345047645673516120108047388059871146205991357828985422585980048170813)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1377626535407173635866185632106289209293316,516740059670928175331773810417488749152716359094528211203969170200,86238945395231561141727832781290027765652977761052,769322778442371257611460858447429697637928825563036627,57422930907853689983775536473474524438137311834139366921758324535384781635190532672875946501614350855842927557630,41524950330254693322815006763967323231008984653796841212093922827771132927]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 324014149293742244123301148338845997932222929719038365504630440774576911315953573371168979896782732481832417776362334850001397292878145214643055479644365512322348983773289471838810710742926870228744566192716933852528357759076261367107349099259212513708864034826874308656620120614449370999560030919011087906746990899100262397816739765214284708132463828077116489219318974594805602746028122874392600284505098526546116027181383645174905301143175735539519479066586046241615708511955293338938261887848978263825081397546077831996185543643825276516579369624215511957542524028831141813561955162565302847022435529749346827755217360887451577720678939442716293813909028898176005621986161343937201831875614366035925080570277708552231460714015313873214091915534751016386683038489503758833016738386133463153853610035024736717298453710437648133823585858803191003079233784976321276196323211699590790568884540684117768034226053710368086946623264958465338790328569712307882549685393746530487664324398082622020648430754282602154375365304496364546069064846988350134795743201411841731546695600164452744481423733469296457963630659733002120094307692638259746138975174084972259776381791858488622645362171600656790709784665372135841350577801418106619105477031826406578918601223936345855014504043610804023807156173688879482901091135183653841288903641815643254136062163866310153807580113557592308149325073037845916185272739230623023507258622576410434571471688543412738618853623331447184059104873148418032296611484163315931124885707850730854908680554733021453792652883447992244415634609462247020395110594990424964809675557298359976367049761150408778497698863548531393196755226166576317970604097017245398248958924332598855260136599319994541333367566911431427844259195228076467049297650856524100944093149927529996894277013215708253093228902816480950762710374466345555341227768971773739411000045240175925879308212890079323404791229806688907658214498510721980759060252745173054328601820074687747267797371388407671150188654461643552402088751836473810900764413087665485775621496667546148676857200533521507114479263908958717805859610480160551177457702723857539978610437222094290555621494655307956217464397162257170056966071867700365973077533608893861193349479467559948114683906785440834940474614805002586619200981412908690922959300068280326214755188846655586664097179196808414814398997599310087813005489066015339862602374323235066389149022442627175573566749770248420216955696594673593368534542410548403575054886380234573437018187926456030649429232200658072986470925914699057729667205040006941556092066232576954455506011311363118536938960169403593527011710856105405748515049337836941754080269469072325407999668903809469994114657131482124929704)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93911471977828522657649030566292833727275340840283,769324606746714631224446022327464077776893224957164921,232516745622659658588433443785503795796430768620226086769951271534778873855397,430777801144481488205830227612656871228544306150360444450031832953046118410574084622943538736704165340922575344919627541938874987073625088059700062058233303,8578333428843373589102785731243350206959478974571135562424147395909249414192178212508956747415039]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 313299128847744042440731373598883664729108616485795056866725293715634018213455958073901544609913553910060262003996985230490977856709351160789373739597826355153100377457577343011382830399020202504799754003009875186296741552164443519541458154296184019499911455441955477255885072811895107172999983680487184400171107412789706076322572896670438516081942471852683094699034987832137831470757559434712226688369165077473684826816370231608652804958169812915417166228340836236027091397546955384667007093951741629239997493398820683190645726573399169114060360624651283450425809517960763187728927068175566774983535958838257291445282610958962464646844434665728844712361036003503255458287659966187182915560644441960356592293601884899480121717559718879684456493989337652378624332108320300423677081952895087646297654047087984465943137014413980613612060276076188431670100877374237440909066232172815556806548621007551402240298966903967886882031183162437128278357773722351714541632889531767095325895776614320355300268050235970434426919634677708308330004943752717533652766085632254233810207796437102433929859106749737357822584267897458636298494265145522942022350244496223207072936433543100028980270149758781764409628389475685886889017388412765439122128463973834828076795881173590191565505927059808691098001451271337566554621189854258772594277950572080787319951389989626781742340260854147047186599813269559460206122994231441362783342033015591279692316018630257430725254154273565422130607850050758347060228813522094901757604928971702803452775392435869643648896787460045943153475955278803060552048394094197366874644842231115274406117318808698426012154090396082260303928804923784510565787045026294159909113003734006920240354713969285276733974752237762039359846689713670771639997942389885954679035108892504484349514834240505541608872469434615427654026845432211006344985557949209282945248707256059300894281444814215538107753712566445169032959286087214762948904699063978243475402265108185059155658687170760164972432035078881469901624809093067202394124116907035263408453001182652179444907591569234328428090662290674853069130776104815057102584671430840285405112796009560251764554290196300445749547449439972048498750579469503875372211553139379685597485577841563620063440861068143253562704161139816542837084474297632964992425760037833577378002318646400519530155916318097818866534525869108607250770263090300826764843990125736419647494148415555497629371279231471569276156023429510819149641924640851430967639350741186995456683507065523331854783437047261524980179865930136591455519064675293849708777838188155280863727080008731579290620567045918012529582773253364304252961682561404767439066329708739148748300467164624138028384)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15165552162858574738536385749297112021865742285,11463802731668520802478465404194164929851211727,49016220638312289469166167832759881257035310044404647423688664,85080409565396324542186084122765836251,5575665473702500919463666415551081361351426015,769322779602059026542658756096140567386404150496378849,93911471977828522819908346088216190692869616353250,93911471977828522819908355759622747609903014002659,93911471977828522414141310562485566092905100001252,11463802731668520802468786913871326618468663269,422939670205184274317589458397971155925746312888735171486539497446,51628377710592321761220259295988911167897403425316771327688679,11463802731668520802468786913871326617663356904,33797732176027418017769,32765309057825340243946,31436639010990706180075,16227829388544741314287502966669292,19148892559435539948810677101019117,20528096412484591623607817575874542,168166490359351293462280419199753928687,10304662526728900088688150854549488,83086567591551385888401228096664125425,7223874961667506162,36454225456618975281139,232141947287973219868360692,288961608239590436782489589,310731275310006506849583094,20284846157406093997267266570305527,6302292201000262301296195960712762168142651583497593864184,310731128745075759460106233,2268180606174235228270086078458,1339503610007716206116387724041663130124283,18580588894105411372123428577361916,232514095190258375957573315459368265903262348438318361713897934282974353604607]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 25490204511123728013028771313796645526545817489211357664437002751668848408746989257135842311231257422445276058532640364933853949792227518379913527837594222382673380642157427570202121814761153716383271139271569649622763449356557969004634051803027188176076450774945546629329252931730848753832802372983768405556369141453406493007279997070465127287478750909938646210577795449205524229524597220651420214850441686528627993656742625307117266020439999268610991416246365372449063033362505085582990540177888761495395648606688103175512797644094275523614929292553264655586671494632108929640119046802954713013809178329835647715003208181055130356824263921006148832341759094443645986566478029414284182835389486735716335761552587891310231104503590554534472197207224509786746979442938133613573991918286095149060499379480403412223747589563762180633924602603556547178303838468817879390564647796828140926374618463587533521784378470520358096810411819202536916621139330478020450619156645027984490077857083408853093680592667408714909482775113096684392785618436742887952514502983942360402257605287180029310167146379905507605637161380160907401795636474295454335080706515350379998265353258413915428060378930323081957840630722835052516382223126978993583064889718140743973432772128652242350093145550488012200260358455118618168063224749572592482811061231185213886907614073688792017626308069303259899015131814375485508548460442452753295589303812528662096070922044648970998500261296010362840046456041789101690297153707053539573898701844768733910113434267303623779311145723616182198039543264835006233451595473510902629348624803623390263643234295063486669647768904320501876990619541177734352701402582760128908032196081660791621284423326193427797883924867296632307234089045923784687146345005090495890209883933161699268755784417576200879885265962072364078539930285660754381783678382330373368336434494313750710416056377739005810462717404941486695883750611597510065326675414851191718746326652063545962088016251469847835734002241468912900153760660820934444154241537849269707410423446490753986526784480967893829046222326162378590056825854009144690265711429373171752302770554843820338341158687244360980067183277295742615979292015444238448524803634921512140214596115173800171590825403784705235138796333718477466186097787330513015568867906274562352734383113770568218587913692096584062785621942814857399919961499003451685132319480751858541930065016757238206875489496139964435043583325527165454202022901298764592103680100953478119914372743876425797904491046997325046007756096859766192282795651145807335333821923200389605924228264414706814726496145851991186351100735909487155717963438453453853397124832362352205175431617044815837253148355608068789905070402305531741430557089752262463200453339250928777063840166184123561676967409356527101383662943033249325667756431041676825802680442756)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [422940675326105638689624039463371526668200680369587084947822133254,259946060457370807347822599,769322778442371255615266105207675114154500398305427464,769322778442371255614048685261271412227613014084206601,93911471977828522413824302399467123502598681640970,769322778442371255615266105247574388784449807946006540,93911471977828522413824342294757040548310902816781,470665931771575519280751698661049322988855441147492730096046260238,470665931771575519280751698661049322988855441147492730096046522383,93911471977828522413824302398433907658495156338705,769322778442371255614049012116131542082530009213222932,769322778442387607115809161475142535465487474791202838,3464721778320697839906219313964736092107905079878399622411789404127256,422939670205163310535471780167177905317517629879000072787407585305,3464721778320697839906584823151317419099285460345168347151432019787802,76737593905567785562454690169955017700782141312204380771893276,3464721778320697839906219269336023105692983728195915656713878411067421,472311436328896725322906754977828761753817557574793417925950619678,28383000808003156704514742871523250250276438147387048189248069481865855007,63078620529366368220348012384324493419905876822135971716710433,63078620529366368220348012384324493419905876822133769471901731,7700026920088667995647949513088409773176386759829473902628,3464721778320697839906584823151317419099285457927316707902379239555112,3464721778320697839906219447769207283291643903704971718321388846366762,28383000808003156704511749715902338615398296896635605521890725719823925291,579269232554775118062979751834086117605340193618114302538932994092,28383000808003156704514742871255592297263537248882387461355137249234042925,422939670205163310535471791056214620343207018135582678407277625392,284125314881619706343047224,2268138293475382792267421990969,15603719728785670961591075639334105304034847251431443093900615874703699164370633015702,6302379016025868685446699953287696493987569684747343806953,6302292200999905326000260989111133822090945472807773848042,51629064364377793236138996029206060097628301162821376933675508,1047161832348882280842427510573389924928587220827519242802128173307845674393330348740227940856,51629064364377793414566753637082296072076014959187784652210687]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 106860670943778534828697492780622207528161499393006469909790742903032627794654418869271685550094678725806295539627461963830540069848745516647602677634460908594472669157516613008942180590153293078933627999487652033229953023549529031216003454892658842268372414634656847125268879075448645651337360587004226224208980674465502567665317641912163745275004264077718504841173798452727012113544045390943949512119185355432717457695862428629543379399060673506771939418863714757195227874829266164588801973414248515860121423627367157637778737238819936764428343530943162918527553345714264864167448948722730652510029061479447131508902199555099975121260784896465957151671746415047193878592516410071934513636919652899554432132053017332519819289088473450484187482926388455630570526692796260925922965435675508344510030679636103979938937938690070823722159567866709698160133326466174130070101000039215512953629229072718127039454691835962904602348795261960342478676204615797492709750393030150675055668222197120774859668514910502102546448968012253729034384191571037308799271277030357919620683063408831362561813063224180152777795445468798102792142629036048382435637286785949989530688333811728569035298945003567250191737421601902895203481399207040216645939012611858379372168663300545943923128290376782685857533574028622916166613183664420797866637188628158961083794716054043604969734662091986839857286918095155060305545582877697832243687002702857090789103466605134002876614008021624727626676156576700496234396669530723824636482382366916519940096023916812034786751493991278473953776415387202163046843838990594356614158230314644536049936341441008633440067036514196678031292975482554905282675805224059658301319928136727153942673164025307464024610988979022261794052231353182684947331441179866808836275039551786549334457143067712275030924843891111945544801409339566846184453198078617496633097369893064594972322616883590910369226145519173778653538332365203615521351749682236084825880518552281318072827650993762785124423801237134643914027644297183389971872951643386019813017651448259679950086286793409641628213231792483798744083517674770513570967386308617001470377662110348753085367112970661470390562288644264964289356019140370884834415521615451481609280087249184444073180734989579909719214836833122033794081885252934535915809892438446685029216590030784869608447045384970777550503332848993223392788728216801862160250178083074137905097866015310132628789613376691803013518050148950193637007702517473419806324815691505058636483562325733192411671531229860531748794820769559584241221482949433336890822199601175688289594970398781614788479075505251098643272213296766304130681410185553133673183815045747570722524157301285158703291476288764131797358678927474856617350840857849374344093799571762353892441282515504906724776466528499130560304255189447710008861380413362843498679661005388707925368707085251139497450331443503433745513760206389718511067554459970213502395558981878900219766208657176114219214424728418284145323260914373169926148272326863903315030798696397)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1399389981893129980770115590072183424992217]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 474 s25 16896 (Replay.Compact.unpack 474 16896 80397502022935944841615882679786016079908499473044926176232151907738419497755323196469226882662873596610370701172087046653560104658952847242444448210958407875498901010267156639953358557960006418733477715744681703947350945839255739271474288476413596412572304341270091001391672905857942928486287116359935968368087288741114112187128062104377208265513522361785899617912222802901919402925590808320384948812990513245290103370437787806345627150474796496376358692459117517353519743192081843877481904843001112919816436119166284436190031247951903354777250938308888885114886946846370334291342620290678972305511192775911227399016189429947716191222263509723942242986417870604703306456477559999325268437683372154979799614086973011105323941270127422670465022408953631433223470543842332393594514268720517640965914247839592039956565608671136039999456062678428723230156457355074607411031186639603769180174201588807401975253365086243952503246433869997501579368117731873095595495551197613694002262510516589239062659771004696350173398712635862452630142175104098924453857120507195938782841125502244142352902766424159451571643041096364572132660390071697313525529095493284428680716026214515361631893378090766440960045485844033706343143110388100235511741860409698049369231339513708632136068038042540242262670158727078170915103690816793969310231988869593548352808487354261540523882309795513387250307914423216609429340522152892378545746122037969079985377449258989486772081867938324521537697230348112972279276809552848384751186147516293591915351827927872194093594083023638277215961691898642603961793812852168125127155973984317968276282433649391537663809274161937089341818336043348798387858461170765818887573062309436068612224704199660849991309534724011070619544214918535022026549278012625431951110014810183042885453529700537822865675580989020655298665827152941790367479820454485477717065443037138936530279377993314048908952428424935628540883150815624383758811174934468008953483638673361143044546171327164036205304733955365357939100259217257902642118913418929790699210751489667116130768424950536496246825360586032333310638011946892793155984903387539994636551690772906437276396735335815671728730109799625672034742536210644204333734111016760249933184554160865094874203281936251245044555800291540411336282743560161018558190530644012271793433434826863234626331465493924089371603221517622901647215742387069900815243727027934099769911625760836478698290002388957849537436258467988693531339680095287602383530383965253265342524971188284590441883556752066964349044052061769906788675041548385384256564902213323363003682228247466443345692580)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227917893323469094912000 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17369
  rw [show get s26 17369 = 231584178501592337520581971511847782520595442829027730227917893323469094912000 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227917893323469094912000 : Nat).testBit i → i=29 ∨ i=41 ∨ i=52 ∨ i=64 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227917893323469094912000 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227917893323469094912000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227917893323469094912000 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=52 ∨ i.val=64 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
