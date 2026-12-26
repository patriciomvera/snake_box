import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 2348867587))) (.fork (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 18143082831881) (leaf 44531361898505))) (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 97317584773263)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 48929945329673) (leaf 48930482233353)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 1302559) (leaf 52229017165839)) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 54428711542787))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528894275589)))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 8412526037914533249156)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 56628003282983)) (.fork (leaf 88858040197222780681601030) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747488291))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 103915728511147)) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511141) (.fork (leaf 130304007577765) (leaf 130304812916909)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131403384971431) (leaf 131403384938639))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 62125695688745) (leaf 62126769446959))) (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 136901614297241) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 32439015923739) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 68723839311931)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723839311925)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401697948) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705567))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (leaf 6912925767))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119311039013063)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 121510062301387) (leaf 121509793849541)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 51133264076883) (leaf 51132995624981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785941) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 1761367) (leaf 48934106587207))) (.fork (.fork (leaf 52232775721031) (leaf 65426915254343)) (.fork (leaf 48934106488855) (.fork (leaf 52232641470535) (leaf 65427317907527)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 1794139)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 139103053766869)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 55531981545509) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681061) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808365639))) (.fork (.fork (leaf 56631493189671) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 65427854647335)))) (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 136904835899593) (.fork (leaf 8855486620552901755048) (leaf 61030211084363)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 130307900334283) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129856716849))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419347177) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956283577))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 69827377979507)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727329366109)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985919) (leaf 141304358953151)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 9482770506747171700960)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3391749) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3424517) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3227913) (leaf 3326217))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3326221)) (.fork (leaf 3293455) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3227925) (leaf 3277077)))) (.fork (.fork (.fork (leaf 3326229) (leaf 3211543)) (.fork (leaf 3424537) (leaf 3522841))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3359007) (leaf 3522847)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3309861) (leaf 3326245))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3326247) (leaf 3408169)))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3457327) (.fork (leaf 3391797) (leaf 3424565)))))) (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3424585)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3227987) (leaf 3277139))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539287))))) (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3178845) (leaf 3277149))) (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3228003) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3424615) (.fork (leaf 3539303) (leaf 3309933)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3539315) (leaf 3228023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1138823))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 14227767303) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10604339230)) (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080734260)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 14228217940) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 86871887822876) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 10469629980) (.fork (leaf 13892812828) (leaf 116558702215196)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12482895930) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 14227767375) (leaf 15033172047)))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 16912449615)) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 3, 15] (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 1 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.bitC 58 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,9395474433,5100638210,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,151735020720143,46182978195472,81367350284305,81369497767954,151738241945619,151742536912916,327691245096981,362875617185814,327692318838807,362876690927640,362878838411289,433247582588954,50583172648989,59379265671198,332092513292319,340888606314528,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,85771840229414,94567933251623,94568470122536,217714846175273,367281180872746,376077273894955,376077810765868,499223113076781,499224186818606,23356280879,27651248176,27651706929,57720213555,62015180852,62015639605,195732667797559,195734815412280,178140479787065,230921334984762,195732665831483,477244156055613,512428528144446,459649820430399,512430675628096,477242006474817,512426378563650,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,178141555494988,204530908565581,204529834561614,239718501879887,486040249208912,486039175204945,486039173369938,21745864788,25503961174,29798928472,21206896730,408630210234900743977504859,32174977212080062009436,195736426352733,208931102888030,261707661021279,195736424386656,208930565886049,261709271634018,490440443531363,490439906529380,472846644777061,490439904563302,543216462696551,208932176760936,204533591281769,208931637792874,490441517404267,486042931925100,490440980271213,490440978436206,481642737930351,427975384820241810414702704,34536448719079703908465,244119770468466,244119233466483,226525971714164,261713567125621,244119231500406,261711417544823,512434432610424,525628574109817,508035312357498,543222907768955,525628572143740,543220758188157,244120844341374,239722258862207,244120305373312,521231601340545,525629647851650,525629646016643,516831405510788,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26577834129,26576785554,22281818259,3664450022650534889795930886292,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,274910391472293,266113224183974,266113223659687,266113222611112,274909317206185,274909316681898,274909315633323,257312835670188,257312834621613,257308539654318,556419732115631,547622564827312,547622564303025,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,279308438048953,266113761120442,266113760596155,279307900653756,279307900129469,560817778692286,547623101763775,547623101239488,547623100190913,560817240772802,560817239724227,543220758712516,543216463745221,279309511921862,274910928015559,274910927491272,274910926442697,279308974526666,279308974002379,279308972953804,560818852565197,556420268658894,556420268134607,556420267086032,560818315170001,560818314645714,560818313597139,552017925607636,552013630640341,379611858025047785011482839,18986355933254229854498149997875418,33649887875507965694172,295012731564574974149791966,2525699939344351588941450088672,25962752021863400147132925538177249,27451673835331179581668,295005647204103767823323367,3367337155829698736959615799528,33588581533914097254983533853282540,30506011840789485172599468301488365,25962752021863695240977312612389102,311907879299243541086212336,23909610725211147210993,2416152819,4026765557,6174249206,10469216503,36780085497,38390698235,40538181885,44833149183,3490025729,4026896643,7248122117,11543089415,37853958409,38390829323,41612054797,45907022095,129756600832272,116561923903761,116561923379474,129756063437075,129756062912788,402469848453397,411265941475606,398071264547095,398071264022808,411266478346521,402469311058202,402469310533915,411265403556124,391706724463775440139620637,391704363136410020340699422,391706724319651455163306271,31289353326164871090464,33650536567599693697313,394124871286943072905269538,33945864629959086248227,191337842970916,186939257491749,472847183614246,481643276636455,468448598135080,481643813507369,481642737668394,226526510551339,235322603573548,222127925072173,508035851194670,516831944216879,503637265715504,516831405248817,25962752060549764190503219527389491,25962752060549764262585005237047605,25962752079897299832976133247766839,2525699946428766109927489311035,110874169660,86178107709,305892768649057683332469055,257527913381994995692802369,111947714882,86177911108,111947911493,110876397894,3050432971794649084212494340423,3733767402735228284338795843915,20203726429766389912307142815322449,295012141304800008190693714,461828554846805744978694484,461828554846755158853521750,473913975381508598435877207,2476177510334555939557612818776,494455678061052546466845018,4100197654363700845708936089954,2060145022143449308805405741411,117296390357397353511685126152612004619517305622884,2198811231504886504403895882085,113021456742,116243075432,301056917940763964056211818,2416735832577565334771339530603,461828554846805749273661805,295010370147117758516138351,278084965896596592349352305,31288614639056880046451,3060342529211794655077981491572,85080896343200216257398988732896514424,110339330425,102823137658,102286266747,113023684988,2436495720376259463441191375229,297423793991242605182685566,28042366043830084112768,229723062631056051436032385,102284431746,3773395991840173693419877044611,696981374102783336584288512231770890441092,110337495429,696979375635865440794415236090395668844935,66464969889521584183671066191439466891,478750269027835068952154508,484784271504135513069195662,102285480336,308304126367774272855937426,113022505363,27747218134252147839381,3783299521305122794240196153750,8600633083084024076584563507335579,308303240906006947791933852,470287788290532664729211294,105505984927,470277161668759962972721568,67797605706495997883648211980384342436,301055294375075096216506791,24015571433298488652639064568369580,3723877189608053071708579172782,70456386216624327301416111297609929135,3763492480381354750471275680176,111948763571,301056475002715806500065718,3050424501049752422387882791351,102286004665,37192671763905632932283,106577957308,111950074301,3793203041324257920268678074815,102284038592,3773381483992414502928971338177,284130628156466261864092099,82956292548,3525797111177821447951515521477,37634727005355653272006,301050276302176920407773639,4169529558678970041954773569993,114095002058,102820712908,112487010765,203122561411852428332896718,284125610047548079492993488,10385831768338971542009828030419410,1881880445346907620353327534547,2079960525695456527984223687124,696982703330274003277621201394617241899479,302259054529800367040696792,34536232493505190302170,3050428136091370625695795515867,2466237713242430244858865783260,2436495720376259463441191571933,2466273982050450724810612576734,36749283289814641971681,302259202175839138057359843,308303240906033336071000548,308303093296051949375623653,37634654943360616010214,114094805479,101209903592,696981374102783336584288512231770889916906,37192671561568915329516,3763492480381408740881655828973,302266581756288516842918382,37488324078818037895667,37193104116044647141880,3525793483219698919142050632185,3793203039553154298817187156474,308312391481982579375968763,4120019211105230444888229417468,301058836456188620449812990,5709671416650001093298491492202667134189605375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 261130606285140350388392148279346578410880266004204621375836924705510785056849082419188600107468449043956112793177412082939082208481543474287328340094792920774256589057720659745914900374915305272652199683842775692387561666703670889384955063849542977759162867810131869532227550283547186614659132460172759632601882068712910049116291390407674670966944651120985178630678851913998773423672162765161166098808959802692334087165149052630089966182532222396093014827827716673723304240384551675966650836199191920676793840820457425184918140649571915513295003419924732795219246461282578226123690028651477509363878990155046649948364858256084934541256798013532926192985812821504860758709006443400437080108136085181661672411436995891110715102732534278834482519724477334865265643335502729538187281561182659706486273133910125319694583497144860999596185987998864963767742936294500769567860714865372064019030052160091479709698077554035314187484601543357571467783785234819274624486072637139923271729325571575349800211612792734919612476134013318564930637658392595211299097347447292893652112157224948855439541704022457729400786963393198170176330501624232255793881387234394068945479453605058662648680838787457573882201931401727795150947109558262334310857870557389583049857244766931125841683354745090592822643193394767133002634136248323943338016562689469034586397071412105490307700694358558955261032251661872655732984939042764962742495445934357336700134224797072264496741282939801736352945394617945175060708072416673211111524919913773594366895588951228260955994436749251609849170122576314366902730430910636282497144451148399408811559378824021765208043276039065247496337822317722092692038122857335345922107027752008722129241717929005030870399841205436211896907022677010815886044167383218655731337541488274239933984074173886098967850647064293453620028971328875107523284691709759835365545241677039761541931672948622397092562729588096507772564955172651178183764162981861412071722717437076425285709347515060196312525345337311300557942925022364666615031243500406692148836483989128134247423927683545064787001922578082999499856700364926357810976036561882034992427656505948734916450906134746264426697399562208403318443749905221770507477008986532231534634616260252479354590476072226902029744400745537788659533238045613534812637268952391640409485266249507102791324118033521322898408218242380908104033270740606031475428304223404121392848750679192887787037706559749176047559269277232467187659138983707487755611959284679556657267949535859311163161955459150556903548721691686431833973450766332451864808885241325185627710789421445067391169231330092676991071234600168937911095220625921747598836781744619528722850600391001607500270179908911327328084460354386179038131365778700917942010752498650111152451751703475237750382240296854641773679655856153513207136321585722450322460206848171732059163839963791704569220434789917473518060673851733401365544574168140402392607200981650224386768496255457530980364379125983552837203190825116527519162897646073202664453116385542489434083702997515485532507538899297876601023606058124758242962649494420200258712065442138209770429516805964772925116544160472243757362218634263283044533817041702140678798137197846738562803975846336926377170355120665113417031337042026078184557443408613175924581435677499571999479429696594324283422913017778186902864870103588473654332731028809664863277631364417961851734939188500295823964639585843674682974429441272709670516837382070268912653479805496925131799526269576750435039629912935399879361567442278055759830454150777131707338075688005735036108298437296924956002589078101913932203922893043539243850643130018491604288755163746844229404576238141050061435424491684432954219841150849948947793571925167456054086542388609935745014057250588942697452725545569488759218139227809981983712065118253793442561736270199186204313387089539101407867841037428170149998441491545802294958806055846600424626052302887028098165481029049491009312414131655188868420306567744027123734093186552990170141623510882859825440529416242590226039713810179440215330836487100066816771392305965938391974581018834286967681158831805841343525508856374543824452760680953990741969804032455459917407090161507091640814521478353289752433465136207216492977275471107779047636890641752848621248171405976876689246038223289397393951483569462002626842021656891295801987032668380545941506)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [84416119848346442007584596206913098243,24989077542822864908519858592584196,3773395991840173693417729036805,70456386216624323759461067773664432649,372358007887384040822149644,115170382349,461828554846790351815905807,24177890131257704209623073411109394,30992789678531565930422283925426707,3783298311641415349487571767828,30992789678531565876414272769593877,4129908215306549972306515071513,479948568225676996370371099,3733781910583041524623105069597,70452816175774495827795735522111001120,101210690081,479958604479581744309408291,70457359891139638563532955323616924198,110873776679,696975387951878086046353748768250269405736,3733781910583005487027845075497,3119763659362643182769737044525,696982703574227489305465605738508566008369,30506011848043778176258150432543283,302259497341767518455140916,3783299521304960605267365433911,455783925748717205942374969,2416735828444972180940004954682,114097164860,4209150892753042071183292895805,31073919316944844212372974356173375,37635771961429442105921,2545513032866859723422497837642,2436488466673677722497690833483,696978715322273227601225813210044405649996,3723877189608053071699988222544,3733781919733707576651456385617,4120019209924494691390555951698,3723878398533908723922275439188,3723878398533908688737902826070,116242879063,1862074615562820714623477650008,22068380834827200363113491885986394,2436495720376259463445486867035,3773381488715303467134850044510,25962752021863695313052498836361826,2931643918988356115240303333987,25962752060549764298616000473764453,2436488466673677724694029636198,102821302887,3763492480381300654491941311091,30506011840789780536712618435154548,113021063797,3763492480381408776077034001015,36749337333016075899514,4209121870120538982411681272444,3050424501787622185336264856189,33650104151658132509311,2476177510334501825987165655680,305885979580639835958940289,305885979562621034839184002,114094019203,305894981663805400258056836,113020539525,110873252486,25962752060549764298607203038302857,295005647186089369313841802,302259497341767517918794379,2476107384224474260752938898060,305885979634683029876970126,696982702843971547809695795325185538790031,28558900526089675536221329599468176,109799772817,461828554846790343225610898,2416716485041508486718147039891,37339633152170875228821,696967412583903376551116235834102146798231,29856974723800044570495402229895832,372366714822651027402134170,372367305118461386107785883,3733781910583041515824864039580,2466199027616526871086307971742,116241765023,30506011840787714231125196656087712,5397335743342004957008384139956039195459457697,20528116213481033975518439001690788,34831632655246777520806,3050424501049698372594478256808,111949288107,2466271563903663596975080739500,276877368242553078756577968,696981374102783355927101626065837685215922,83086648750900355681845256572353122996,696981372074324490308988527741520248083133,84415795448678549124482310457865507519,361484464525216039005655746,70456386216624325530816945786311742147,9317956058027188911068416241286539404453251273538647954119,99063206600,3179184780067605682467221541577,25962752021863695096846731642180298,2047375332365407684828060050179816663683789,84415795448678549124518348053125010126,454574999821002989960434384,379620269776376397172642513,36602447773617727247061,299836625972093283296219862,3783299521304906568672933286615,85080896283817780883480220993607144152,3793203040733890052314860622553,696981374102783361978372380764608531010267,116241961692,114096771813,696978714916565619247766071659951260046055,2436495720376259463439580762856,23909826915584906826474,297423793991242611088888555,302267467254038449236808429,33649779844097590301423,36601258895891119215345,20284846164662158320711406885868276,23909718829193849737974,696981373615926245292694270235690526577399,33059484033738884518652,4540129834176254723,23909772878986988360452,32321614270791040504582,270822406301289403860783879,37191554706249824998153,3773395996563116707419159270154,301058836672403184003355403,37486702611429177889549,470287197922664710911759119,459410703171527897864082193,30506011840789780536690616122512148,33060384698677232177942,3773396000105323967916474635031,5709671416650001142840272022768066078206071578,2466254643221347166923028042523,2515784337298990773598057009949,2377133843235266624492458087198,278084522940441686430323487,2377115705658155273126285284128,2218658173032152608243228480289,2466258271770738283597288837922,2515764992124405432535915303715,2278072040624018564600384328484,2466254643222373994235138282278,3763492480381408751883483222824,32173968282603196322602,32174472685761461818155,27451601799733551108908,34535655966782998516525,33945143970446965805870,34535655962384952005423,31583672463447323906864,29517817253581004346161,31436639013189729227570,355432160788891122726409011,360275537912893099765470004,340930363327552033328272181,442485446296811935570006838,336094070185619924984599351,319167042135229309839872824,319167042423459685991584569,355439244482743809409618746,355439244482730615270085435,423142632912737698656752444,308303831273901293110203200,2317670402008572980256427610945,406213243949297436000260930,324003336069812545592398659,297422908529495076428682052,297423793973223807016080198,1267801729533547841065361478471,3763491271455336935668464653128,3723878398533908715125376586569,1257893369531489613829794566986,2476177509596668168808595821387,8600633083084024328786146398638924,30911660032861337989466484223644493,35049271596843900279592537636475726,696981374102595161235098419262847787504463,493256788495342665231176528,493257378863210619048629073,483583611051007752809288530,4278463442890525758129441542995,4278463445251997265129083442004,4278468282136083506145896502101,4090272371908672979719595070295,4129850183324784999436325655385,113023030106,4169464264581917168233097630556,4169507793586349827613654258526,4169524721794883800937960510304,475112864947218479671546722,475123491568991181428036452,106577564517,106578547558,106579530599,106580185960,479956833592163865285170026,479959195063670864927069036,3931849907134657444862888711022,484794898125908214825685872,108725244785,489619974782594029768020851,489630601404366731524510581,109799379830,109798790007,109798921080,109798986617,109799183226,109799707515,109799904124,282920816586768161509872509,282920816586768159362388862,282920816586768155604292479,282920816586783554941096832,282920816586768157751776129,282920816586768158288647042,282920816586801147127141251,282920816586768127417881476,282920816586768156141163397,282920816586768141108777862,2317687329478840810085414736775,2317687329479129040465861415816,2317699420803900954982858232713,2317687330660261093148757726090,2515777080644479486748745667467,2317687329479345213251196425100,2317687329479237126858528920461,2317694585100622496465085666190,2456355958758781233551977091983,2495970040015913402349822808976,2317687329478804772491765748625,34536232493501968683922,30255578934535570723731,34682797512225863111572,4863953572553266071,4863988756925354906,25680714368654209061789,25680678313468911031200,32470161148247404024738,454574852247070182097589156,1198451700629332496592531133352,522736861222880464553241431856947595973546,1723408403692193909041206793134,24795342688717003559859,285340734711818994744169396,388084079742198385351594933,2525695107773648276458404778934,2416739461273719756116578145207,4576066273292424121,2317670402008627025684533744570,26043881732822558899625518589285307,308312981777792936201655228,30831778316589461103425851427263423,270825064199759061132022721,460619628919076135833965506,696981374102832883205835612903788915725253,302267467019816075650634695,1377629194593401295419422526826369738511307,156867889997223168094090569998993855437,2476164203885642158507327034318,224883226236867782588109775,210376116185319447156626384,308312391481982578569745361,2436525944407211570107343934418,264782796933714012697236436,670544265674265077759149290484357605844990015751197660,1219719562930948037182160720064464384889823,411048357058066173695497185,270826835087190140470203363,11107099725437737976165628399232131088874607591,696981374102783355927101626065837685740520,308312391481967185406956521,218840368692951995351569387,3763492480381300689674970960876,277154422952952319775224271699651990511,2476177510334501916153293149168,67134046473138351511050577483606922226,277153449070441320806481346283101098997,696978715322273223973710376501422668944375,102285612024,3723878398533656513547049145337,277153449228916991009379161167478526971,31583672470044662273020,224883226236858984347603965,593522904539841064509327857251793105982462,4159633292952730481638818845695]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 127748144160736323514588146668715878593102193758286389066729264258143609557909064000660626400411391050955965804500129097282090599006722312265473139047316262585702753726993594138750894019573636535963507608291332867102859156154620354597842633565372564927278596578487558572229357454254150680604736365340617777658423717891494866178957646634122837913288957058493271883191910799265242573834959436460333983779301218182972320829141853184959820926811038096970005216488653631875464352586976897500469004851520903816272045869167555301419070039286645636512828230729086373129723872793885424003871559620298321986644348762493351331927375940652030709652442729388104129851481446300220333951134431342748085013144297007368338673587532324814701770881512337500508374507926823419229801531597947775623450125343642823243712068940799274320383480618849867217112225226351989720540887009227329193058056106911981801180695834030879363403867915333124977506855336415577107383539804845559547494346174409707366396224070907278571058057547670517506917588953573043295270038135522862692961567881052970977142381202323783795102004982839283241025305696948137988219337228881034775513273343945458771109166389695533595640762752652759891819849507829289176387483165051075626570508942681255747415498334928227397134371559768410285604463029390347486975468928688532370766785374676544407040073166452559143636034520826555557109793167724744046576234206028502134291206035219701723539528474862718458914410268079205510037003244284369412600184782223393957087292994889985334879225811281535428151472230966997437553708663945139032420451637845875590509558988031454131735888930538733068530616338852554692300397010361562878231980507276493731378792812047562022823959699986193791199008035301354392762552523060920862420009796837833149415599482344319312433662594449748299376096045690964668944534194160711542922726343481917987090638219974934086827712639932897403602412243510891277862326333837084152530155459919187708216876389050840995828723819206929851581873345186929903973041512979006980043304322351140320672327729038453925145001217195163823341975899375851120510966039652479843310127720308094716064737990293331211689132374850046594813298938230691618736472529280600829900227230868330419549898960326809183989772410159379652766835884969385390742456507157372789593512601774642153259741770598548954859819929996356839802118122343121235882592576185237399480674587502953861936000538211484467560796730858917122823246918903597238749736321496357261453598487733724261947644269704481128444533229306953605265971168574803151252369144350413044766741631302240318035119618887632855182761672769607160989734755841416891586854557518266277606562025511765419516112649930948629183241526532164262650599555175037674605839837102317835064014585282766977959117358348140509051304400494207382028496163771959453166819115537663199371394211085119517814843046170855120289337631509664427828665103372948655279621638857812604955302670371708458631213549046907063230226236822413765065381148371968237659008323601976183581497414785536356768385376643038588694928253315945687957201849811828883597720418797942527281637462715982591017724553690271614248183444725976713376509644057983297251520152115391957932282346163811481922080186646730601818681104554116720065328588438813303363912371497135648206428422871171239154018623362821522948801079813752122764444141024038707075745584421378029713111577863166958551001869309482734933360690758863237398529952254201343118503653326809499693621763928637704774462693680812890963948077359198121094853067030858151469429480398963471430290390212251667476639565696684082738295955158896030401746462726689287546099015596993462411861128298788260698079904123795332294717739158663300129982887396452635979686290497699721509703168133149042093727056437820043773336996700190115955372782350375108431113665254996891254093317129587372354933886996901440768868213763006937280538757868685576431854314970696437416822558671715445187616894085238683518400127981817653741214403425172300987364316775532957980171635526711864542039966765525061075528)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [279289906678997778231399425,2218658173474874466012257719298,1812561850579875405708351378440,36601637270827585770506,37191933081186291553292,163513705180270131314024230653755331597,297423793973217209137468431,30992789678531565876379088396981264,32173968282603196486673,36306615475246240863252,3060328028448395935792596390934,3723985993964926174641591161879,3109858921414632362678089487384,304672329250560599309292569,26043881727984345999176293940335647,470287197976725500236960801,2832520458062155433599218324520,26043881727981984815934859117728814,4040787420632753455921579234355,1125473186273193690495435806302118689965776031868654647,9219876341950002712538610774481967670696676635023635518522,9612937585880030404177053209725538007038655396531092526145,117291216067217618419757989511375169434893341103189,10304662541231287863867394925827161,20447055915424219487674521726358619,3733781917667456045622029194332,10304662541231287863851998541517920,696982703330828670540887690939094566999138,2218658173031143797527308801126,45677323562231731524274072920384882694458347557991,295012731672674566862410856,32911838036754411623530,25475914766627096899847911732515947,1328615238961551985236105982890215088198764,1388516896887678726222996641882120607732848,631633201055779883844005971854961755231346,275662538654002191240336500,1350403942564537833399225782042702287705217,15172846946064592977805315045987473,27452052210267646137491,152879800381494263680186477704949666965,24096770406033785638477357816878234,194660524026999681231361179,1361285005047542407635135691335782567384220,1285060426603059688524797302272658282255518,696978714185903634628921937929201616295071,27451889966313866499233,34831632655242214118563,275662537915365662125954212,277154422952952319775224271699652515003,3179184781248089192591434486972,696982703574217583366856150860193460917441,10304662541236600580203819610641603,46773628212527706754082531005969578700744889144517,286547741313379242513241298,11240887867063642683024572968393409881541842132,555397985947615214664174516283795818288341,295010370201167567220511958,1372184672503469469728330842999769879418073,516713542176878468666013457419403722997683510306693115406431950054,696981374102832883207163850541287111136489,696978715322273238481558189741706977776875,3109856503562993133419739550956,10225193418219527299371861103900852836386578946086748230912,28042438110221288936706,1361287663909043520254777381361671472125188,227305653569584767202825478,1361289658887129437629985866436475190383882,2218658172440847987169676891403,1285060426603059688532028570113119282402572,31731534681601819612429,19230042004891512724025267222091022,2416720116099134423836301366543,3060342538067312797528396535056,85080734113695610434880810926969328914,259947093583189105867265300,2436561009897618968197820126486,30992789678531565876414268742538519,256315296249730074923406617,270830672298319798999455003,291386101481408735602808093,301058541308287839143499039,691536856231969060364920366684918390986018,34093618750726335108388,1782829525577892162237975368997,188614860848215382859584806,4143813095423579431,461828407020607583086941480,25962752060549764298589608973473065,2218658173032098565047700034858,168167626213903181131345639724951934253,3050424501049698372587767829806,388084079850297963568534835,3773395991840137655824617051444,24989077562165678022353925388408117,37634727000958949561655,368630587504384558099034338854549255706596207107438399000956245381,3423140386208716167,24989127097901136785827552086332808,37193104124854432077195,25962742176372263129399068762051981,10323273131373531958878941419881065943535282471914682127764,17525824341162468728607610947966359,222466703393909317098968473,304676020545159103629890971,152211778473264909495234784030880568733,2515784337298990635059591910814,23909772878988867474847,493260478438632557954405793,3723877189608053051911195858339,2227012519653604516969650643044061765899684,30506011840789780536712614946051493,36602447894566155883944,275661653210269060995618218,275659882106665202764092844,85080895838114635599865756829499790766,270822407868612443466765743,19797493857452180447155474391045555,696981374102832885625458337764288428250548,37634781048553328580021,3050435381382074904257051628982,36749337333015270102455,32617194543530491057592,2515764992124333247398260118969,28558900518836120726619945607927226,164838876416803102332665157564029081020,1604558906218305766707298178494,217632328424945755207800256,2060145022143431281212756727233,305885979526585640750290370,10304682343441378528099473394308551,23909790886787887797704,295005647150023188899534282,44214974365898902536844484252674918008472383722956,2387032521352044518912463148493,2416735833167915194939288622542,44214974365894249751705042562472903095274088568273,4120019202840080170391631828434,1355848464654430051047490533063173717497299,93912587309125650587803057245096615294962810885589,305886127208576210755786198,3050387024349290319090063021527,203121970107112593835693528,37635789863667294770652,36306507388855183971806,13203380631230153812631440553786947424513824223,297423794045288006176937440,19310735829168727630717462821410273,302264220284781517201020386,25070326037989090799962321417180643,31584627239762734585316,34979170576848733148645,2476144861367676229619079419366,37487819466748268156392,2466202654393805274084086126058,25680714304861597832684,302267762492004611255801325,35049241881443712377145271124760046,84415795567531677508404396564602951152,305893063778893483495560690,218841106670827709916255731,30830500685096632955841576960923124,168166165811068934301803549319557420539,36158428903343928514045,295005647204103770776638974,155537363372568446276405229463584773631]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2386476633190731177942002844454285886963377557550713605512902461555001210721458871816658387865195187927444302914695051817579237243267268959686696181292336313061018367846838348459602938926907480199473613543367874036239347112565941475438161487491734416656308958771352086563675841907826581608355845320160754617928254031049937845927159514293413961473961856654876497208505474654081571454954112754919677591060924699652304965068652365698327028322983834792154662019411574013820147344854320595002641055283357871097237008338330665855900410347978488260052259376829892325559399631319353896500675971538435548370831086611743459610547759594625677359300923873286255111054236604535201143685838442052624341904080029852481693004580675228586102349995468974527916432876997054215166062729855340960774005142090133395749890583401034011037513709649252609677623151024396884480586719407739061908857716958025806900223238272532772441550436971078893536126007263561392445674218617736857784190572894537276722494234456251468154164112198371128904100447463966951144512585027583880180226496311384134654299294662303125466007451439232572173101070674673766859568500482478276586321910216182066465615476966813408157794758564373804793645528822237488730619445488170686502622165012715330265095756270293622160097034508990990367928802848211850047210003247315205900928524015648537288522506255789906385070475952507969211350865957640375612818817003469336975991413201910949840550683724050733025390746324304187655380254430499622214518056868987915304937659339718206287502758097919205060636549284469399094778801967929772184702142908418348515676165754143557811542726570881959117090504599425655075250355139587928123296590760050508418526297625070080012346530615777615050711668882670174434019094257532692060081396766942713940670217208781773781668425374864268889751100802313734838309223579161436704573210330274307344922029689416946922899782587950067247527241631238608938237833303874043121349647908750755137494014046193348156341721287452690936691056947149491412328213493374915024336782753416737387702166105797576639858244501469257235122030551660980721457855754164494267579145034687224395470146066071881348918081336081726691129296442264258930170371784634853679113666032760314420366664430802631185730398681339688263405450806630906180680753353470286495264283172957218526976029139349520707929689177987571916310567952699126874524388850772471444787593126086265251046785553941998639489234425782699795262613609193061270520779058590493086712515054617645143898776830691594530246373314921461440095208194992549692425150003054785215954810312902015362404538434613640047818419244661724625292500439004343241151632676108504879595232489101617624438574687304576502628682168498310697705252652300180323770348372794641283547883141771956519364962621331496329618716317732418664470013080337782834331748458448628435300618868042378299879985580884707790437823063013366659204355742854185595739667551255638752473188671004708861189561585986484111888954479582444652410574550843306849050885578060456132597798616374229937770133914254561327548355512280976936575726608691218356915148520100569343999968560833845149101654820730870914761287812051203691796755208764332682790112502530252624073921454683647395191511096285800248699201272123283230872536247210319751924191133268375050571684983459948140497432049485085344279694031699637603566158082447742585186448237072286289553717819552408586338425003946833615481489343388331637828965309438617603342450683236862622054194060081759907282557444722645192297415754)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [383170293290662524400346080925110632539191517112374808,36749301299813494134298,257528356446190115056555548,33797732162838648165921,3723878398533872664338930374183,67797524626382444011397843746247808553,459410703171492704633394731,203122561970193216125670957,25962752021863400147132925269546542,297422908529501671079777839,307100807313237028031862320,3723878398533602450560311924276,33832128924828120125821589575046714,270822407382285270320551483,270830672082147016885278268,252571494337873805696005995373471340093,90989450219101622767189100175044505970136272737858,1260165177169609706096111527340017896493736958324053572,3644650234838800546445638768198,36601078573765005841994,475123491568997776618755661,10142403264407387631154403240318547,2931567749578026543114636858965,20284826335851861729320266833139286,22717170333583424771511195684869720,3882326258719940343936451810907,19148456740462739556785849406527070,32616690140372225660512,36602375751210209678949,290177469963009358474122854,33945143977044304172647,37488324131594596030061,3297028587833333358,221259843537527143557633647,4594082886394812016,3927605124642084465,37635645810052944598642,2387034943335700335692430055027,31436639006588096058998,37340461887071689807479,228514579046659712009246328,1604558904890050121407663052409,37634745028553745962618,301056326888280691521787518,459410703171527889005483649,264782796915679820830971523,454574999820965605759784580,2951402603913293970901254084229,3050430545678850488933465331334,4090276000014495575089557378701,165508034338067274143234313648702625422,3723878398533908750318340183695,3763488853161210071018967537296,10304702129925102784113584255571601,10304553583165017636569135665092242,8600633083084024112648552952436371,1355839158841326757917769421841600353277588,1312287004208619690570958978635682527712918,33832327020622881016240913838642839,10385831800987052239343518724789912,162181069650517147179861609111366801050,10304702164991035931339861804750491,10385792185695836269885367168308893,19960169089388443691848181800867486,249923746626636680276808676727407646367,85080409535713576568276696927619389088,77103662238254380351997456043677521569,166172810535768285987940306368754325155,80427868191265308566993721445680715429,85080734143412215417198796830121137830,169496691514600756586147933799960254119,84416120006802767036113277992681084584,11463938880508502269018927886364332921744922281,14317775398827192630992840816747663542198671018,5575817938813371564616359048522071755047769771,44998851013718818127323527692205719690746164482968965794895532,1137445807864647083870656279453923267145172274601891501,60664682252001687756168255950697324383790985523155014730847928,305892915610443749014705849,37339633152170874705596,20528215207575680902292424906118848,226095842306254599969642183,10884048715314325628350915348443376911242893003,2337478649939951478593531975372,305886274782577213576648398,2505820363018980637599341614799,1383067065512405376094352912951174004348625,25962752021863399948941552289355474,696978714916070380360382073191302124803796,155537363610271070067945943285973784280,1743228743095197694121862141658,37488251812312495724252,461847149182795861154797278,305893359215132404367038177,1143453312262792521811033493504168905630055892122343141,10304702164991035156725125017769702,430393531643407235837728488,305894244640800547561445098,25962752021863695295038106232690411,379621450422038109479048942,296213834703536110908839664,1851340786573205404646491160354512563902194,1328615239042711351136616988286623524198133,2525695107773648283055474546422,3783299521305050719057461843704,37340209683300512241402,217629670238307300341061374,36601583168240442185473,83085918465290621703733542857626162947,1306833179064121059883355887641496579348230,763338661371085868614910568844221013894807965869676297,276871169560024181851690762,305885389230764286928852748,165508034357877941549259241934612731661,85080409416844729344488270072202434320,631635859755516942799583328910709858899729,383169560621908991149091840032848311675872798493054739,37634727007558166058772,25962752096817538851017276697384725,270826097595949486737200919,2386996251363792715008245798680,3050424501787622185336264333082,2505877187107096842091067479836,36601582976923270944542,299838396859524362634794783,36601583203424814274337,3179155757435102593695609919267,37486918810581583501094,25680894418060366616360,275668146464145609403307818,270825949751560991858005804,23319422911065019684654,26566049797667009369904,307100808394204299137095473,696978713942881184696612296037158119315250,14848496748621188207568290476594995,20203696714369596246749858442811190,308312981777786339131889463,308310915688318925056415545,2832519253416520878227651761979,5709671387402847277358333035455413774404753214,30993245275525609444835444854232895,696982702843971547809843369277776825292612,165508845664166816708965192033545099078,18498547963760391418614599689312072,18498547963760834194522161316763465,3050356800613450073411470661451,3050424501049698372592063321933,1377587318962081365951398760144853609092947,275666523384999464892766037,276871759909884336914470742,301050276284162521898817367,1388511583788788598091681290216610053625690,85080734143383198392956350007671035739,2476107384224474260752938997596,11374741344232656110176522844867309509098215261,3842681952546502449131768649566,11106805688902250863211567413479196059434358626,10385851610444942238925406371911523,3723878398533368230394339825508,3763492480380958365525756188517,85080895838114635599865763428180498279,4278471909355921905637561997161,2495904748870627799805664827244,24015492190628864643013307981305710,473913089847716669783807855,2525699946428766116524559079281,2347411190672011249870581929842,305885979634683029877069683,6302379014197519762374055617273080836203655604780810508166,422945496140223448787424320874266067201583999807336184712281331644,422945697718739509580233716465255775620094892640738761295004571620,15421809462828296876870345463577429099721633355460501596987933888994890205332113332223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10330633858842833938330839938902713692145867359621647461875495439718364178297366731717071257006482232390011515419842845899110652094388997287903371670569314614387306828021417023943597064413301664684985022530346835545387573727252188022228068668447457165870381154583710812952850501454795088490406849188383335107659979615402105111003947952038155412201685463778989856378605395963211875759189913101248848699035054738674595249139056913742511160113864753210595054421686015660277846361147851532127503041924788231801396744806410806832456844076285754884491307180142519453643444970948239239535267004695591040627227643872911480852936850212701492887826846909519126757492360726040193491037753818036776739154027607144868008769840154068977233087391603492610280936856800002493010665814809747481446869152248456191858018395159592094929122524082672011400733892096882292448998309605537938856617560669338913318145992369697102033389414874372335865626924740488923865469404396822153849798902280362392968072643321557178886514844408127816419636778768778690146232346969948509428267285231858275504701376227968398925436473414470922404224959451632210729394654346849976132601819019005933109910140268323706927081292969446259310541157580178404156525467930424383104458325321140439782864425300026713528377030547247902772943976550674618050333479156382941847067439024354723538872620143977351858376484143770362694239382527332350050823968133371094806067605202954476139218942143363518879878415861241125620971433270620883093412889647666751317656622049952774532842568481726927361501147016066260239776786196619597863711381360897896306979357528649505452214950745511853564283263702475574469531284451799672950345850064321360579570236303019207408343657340750119424198119991367691712054634617809998786225998828985387986937332687343949903639422976983711315031203518700878126320187848074714563367742859494380927406498266197338467474473337713956783627840905315057475937901603586045335866057897619389627120762613016570499695003695111363223875763135309598713060307421206902219795289238226239855109654555280934337554221916709701107066602278794699432441633896531619095359430414543672765339226669162068800204073173427669909341572829612941006892668002241163889021485843255684723676581982465702863582364116879353590080775116137193923182793917257740958590926745710723785963808883683474161944848687765137356893051812321960422693774889924976148793161052335975612475771055490405865597664241507683662308672238885949775735710316460030732956714592757469238980785523694314573137844668247558820012401464228405115530247759614219834118222820679678326891501393189270770598860661643003763317959669344374940135820645106817109484402611356361073141726979328551797664049294826021076751838835032891441470801459435721717295461543775522295610951289118953447444755319287402039821543357182845642396599101352484747267884455842035448164296113569302133383448730455285609760352333167340234004126041324029011310424750483606162600661347970491321386509299863577955273220676868551160450902554866785062718009138236804197184541864745394094823374441919641186213974662577873881734361668889079989364458241540795728835851188148082096105005951812996876888689126234613672405635450694717212715191780487023398570971726556176495041232851403914922326371959295751128199989271609066060040362391230207572405731859807943583471996493853189405180791888018297839370506869650090873408314003374329916347246163778600677719469417537702811349856283395069234285561563701366401459737099595014419288234809195859984197960577803934144298145197658400915259130662480)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51227280861357917185068894593973490534859218449271970144851993,10304583293725960377582953639680080,302259202175839142352951379,6302292200999905456695941575713597190244716062211557955668,224886916450593578097121366,25962752060549764298607201159256151,14686178061553964918808936002230361,1377607923699807780424134752058422789544028,30587141411496276097637285905602653,6302382017950945626550360070097786660985992160255977330803,307093872184388361979369589,36601366995458328402042,217627899927345770741667963,3050406367162404153156858845308,203120790091970217423968407,27389445893480060909144339426238488235380178401903787493740263501106288798,5149955419768603067422090406034060829540010251736688938873738835990696,1851340786573254927083765854024025227696297,301050571432061099081242794,24795018356958080571564,301049538324314381729175725,6302292200999905456695941575713597190244716051216441678003,3437801323762922980910928693978067664709500434269493247899649499601109,3050406367162458202950262364462,299840169602456078488607023,29856974723799454220641849069541685,3723878398533872686337485445519,3644650234838854613822638234026,849415240650838179300410996046792847661483,134471443490243762224105332146567265596027457280429,422945496728860393080507351677969888919790890205762702706442377647,10972968550603923992478006673278454491239422391,422945496753368344726614882092219692395511990113788408873171687901,31338406241236662584680271554862808147066653660317983774546408,189992837283598550873751120015064726682892973468679642361810842616740526982150724371290623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18572035220427403218408064194485003712313609154167785289057707694080069686806427280508016371389131463968280533664701152142576446975635037513307657923196314155680257830178417227660743534366673167451442278239175746126726319432564504042198825567752986747289397236963154554064970873205275201446415834330871116127232795097939633670659822396643156287491467488781954309254612018138948349161171371532717489555134330898231410260745663242037049001788440704873362213559350554366262469245609336988083457950251060197066036288119757641241988355967776117595788459709498770884166510010796065494691756658213452816320672406849036127139709319096833988360185309135725886035876836056894132403276728834488538816263296568338301358224477180623684317101900973559190228688279816110853918269651019724189281033728679913734857527012852846912514945016516289510854105302560782465297274503081893324218044704123023082456094800298262507779645179975316538238475902810437094479903322624745286581939325502429572514905679466952545733718623151107698814088192311646417964885293987846204218453452127682342489537441398379545926344195675055796855731919211669006938515271689956183603470329911312196148969628326006636848568117306945686317794701262657810871696859606935133551016482930525019942656547890996011599783193010453872537350112043910677418884123824582326648560873609861145925757170688861755409628154236970234677352901016626010962258241414224598215578089756528052028146423113564886639420309926131679735578973049029539375895315627566610580252839277234218503664067198045955307932071353093795417075525745647840961544301440262833237895858903718241903800915551159779086794962008693210293641739723777678670651264545255228687984513244543476984636936669242719032147969712874347786499826893641039818965301332637176570186937705703303741486124801338827612650021179498545212179220972568901532353330388596696229345290265855868459218694416145653612745034682058912683513047755093257021890305131434991379510467110628943232968632035485492747715595725914546998755666965328967962137253564742533252273971581364789755328941078516448134048382566677712698143435798122348148530617043505336505034504934826417653425332396747976718620732532523675400430001643527801303393806780148589614695362312659398533703515657702436947939709039957778995559504589134106145150601377451679224092495771086925540893404356109529111760156771094160818109615800628417599986207611027246223158291141803438071307653534562109396168753153220708951550208140449253086572479571170265268576636770414176707904999827042984822365316265857549168382248699850689108131907659590070711816489490631320219592604016032173543032874247748867986984634993779181541393772523087993478176285608878407310658782916476637914435234294626060953511453769442237476072344465451972023072253772174949553656316980134006835312312520590368613144303281312487593371599331181583830192735051984890385295352591502152557413184725708442305692637)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [345601030226698994749563647144771905121712094961596367574856335414973031455274,165508034338052766885824985508929739308,64482214517927163341483563735188935095245877987702431953066549,3783299521305122741461758974519,11330085400677624840964939062950091456837982776,605605137627333441331759074113301608635609162546789520916630870585,295010370147117773816502843,37339579100177643248188,75109576449610175839352382375251352126,9219960152857744753955485298904333518863144319699136944703,2218579583702166693220635777600,86238766766022806636503361471516809559723524102724,6302379018583496550772456746686553768828468050144896358981,3723878398533530359980925164102,2436495720228649482054496197194,284124281611710407660214860,1350402613011954167763103355187189065226835,849412585440368900802466848523251121003092,3892272080959114297225393609301,3852657999701982128428621634134,3971500243473378634818937559639,4011114324730510803615709534808,4040824896299801541337764731481,3921982652528405034947448805978,3971500254099820245943413774939,3852658010328423739553097849436,3892272091585555908349869824605,4050728405987642972412481509982,3931886162216246466022165584479,117292464925288271272839993879268486031638643546720,4232968350564770575676726896988657358104242085582406593155242983037537,57004139701066619050608292713352076936820346264163,57004139673844027181508324834983559838341248784996,33102437573460959558703639044168293,1260175407993308677785321352192424036260568144772536935,18243686587591431418082624043614464056018279016,849415244220879029128342661379044401093225,57003961191643238578319788124891663138177543248491,3892272091585555914945060543084,849415245194553544443146553105021904558701,3825492040294549252986834525848096832944912040492215245422,849412585359288787248594418033022122203759,3825492039561880499453583271607204570624048721773595925104,165508845783010271029999256279255358066,11107110622448441762810362592906628391737498227,56377825827973983312528,6302379018583496550772456178729552753620800967975182932683,299840317266700586930936525,295005647258153567938288334,218841106670827722264287952,1198462580961709028253224442625,37634654943360616012654,3464769506792024823154752361630279667418257183276740607769763312966655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 86734219405240967244194447420074731385258446072412332467689307877006115001413179706714462784878265957690626394460910814573578407598388317124992723989872224516375578562372890163303665482730393608865029898996996374383768140918582559066605099462005131562063153364365470289501157840250346355646298989003615895145895172890124216178546156016518552027336329489865411450490126024054280085323833556987695602460242129785047144011243228398865670357161708072060164791582265452297374459351977939580274395388435388668087230751531302457536450075504296912566437092524550268847771764850121621964039062947675439585318938586168034696380139415049972293140310697061772394513264235310122624796402537233920678923280881631643740871750849507168298869565919366004180980810189323482145784120647230627612245281563991631077016733944020124131175965988120984269743377433328866397845596058682413977392750610177708053857108977478480425823528086489363044325134334846908382949146344851548524650060237281926996703538862315242539085994476007432700722756410131820773608114010364187601909406835415330214415379546304430258791354801441959450996184378783444056805865536185048672582853219758698961484973183637640693869644742950127438585336411473318777054914752467247180936193852785294695147521229796845989161310917693874925971043097099885155496771238147659529136544530025371344333165019190674141096749819715845363928729627955994604615041621916330085760172917336352489467797891925788108181252058593656198837277503577668677108074752711413480581250747136175455486032343738011247002002382200580054389728800260586403425454461597365242813009718574251385437392894384998876871705242583549211205265013100260539164746401210217975820615964176653310841919754170039481482132577045135270721558206117838627615626973065087272365239076670224112670907995126305347994712532148269212363757242657663621086637231374723817196098297665696170869080964160054781079529353334902659499219392818305430708689834516709465508049315845813867765664437215626688257944043907799093741627511093823541807406249492937129777898399657715054507905047557064005150226681614542079449233864001026883441776150241865971918725317647417971726610700047968226751440229988639435231364203930648060972448995311602896368749905062446571187336450219320975007651548547327870029982051884426481724801925974411991995207218340777536795311667469559155246242045239550632659039275695323737068238581231825254648740521723459817386513028613923557371202469348754338368552311249967126657319277101843648318987342608616288525602161868039078263707334094442238421839597695266407858096228309388484783675813573625503767380468160339448415735417965190460129949783541000305310778264481563936411186166744435707268207280030718008651088090872467811978849802274086658035778068902700800534876660374852543225273697980450330987947188482577507445360604356731441916539472305875383050931850807828641101459731568917621644403761894066215286873331982929903482106525063346799162683040404395673884946489213055658079751243277124662326687100856750761705938126670488602121936930179016609)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6958387899927501728364678680454292187407129605,20528254813193571655256284063374347,769333376291930731295465842130072357367419542774357015,27009276309283224034328,308312980876996044913450009,6958491356401762521767549457091928376370994203,25962752079892577376419072032873500,696978715322273227601225777172449145658397,25962752096824622490822376517245983,3169357424292756897252253375520,3723877189608089100496201882659,19797493857452180194920909369121829,6958524030821525810249477257100132283347835943,1257883702847407272653900192808,191033302783254999914650665,2466273990020326920764349258794,1822468994720084232015351913517,849411252804551926388766871377462176128047,213351479115639299944514897552012352565,162184315222353895374032518914072779830,23193337314888424123860321515641487862043283931954128707249037395428780940995560938567,27156904261108635737161,1017729823844438519232797892319090253212413308369574988,686206738833731024390080186178821831303945683651003668384295623799,4248764971648702724182182468728,6958513147102858770824996467109382280234343555,769322778442371263592986849335922890409371876153236613,763340852017741208692573301430893179861155747516521607,696981374102753636903678039636835883293837,165508034338052759654557145047929592975,103686598897603809198485245472714923155,85080734054256348316244412332999449751,6958513141783106814530312307369740347872844952,696981374102545643634264981916586035649690,85080734054256347578266549797810117791,506852769084275470978529416260475773761913907004231579671225048239,33102437573462435370328911288081584,696981374102753636903678039636835883818161,11374735893067915120509756908514564048480509109,37635645818847963880632,2525695111019770718121760627900,20284291498607521620078488072297663,6958491367701579739319659358440761069414849728,1904765420338156429247192498523391769818459926822026162598184098166556346073095457,3437802978910212096160998362386046789301280186729920958801104316800336,20852842771290977060072776491048298,232516966532475813256719545491579474350818455421731244724104695700468901223845,11374735893067914823381177151526807377391001004,37193103907133142900143,75530207895165399195538749400692176904734547425427617699732917,24015571433298488652639065106161078,3437807917030822008257143798750172009878839712118536412646312743149048,51227329925148774145271269004813703886464562255410953825951231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 103177011492072547156774796752558284523369794534215076005411655872610777251978044847357789502918890366382449860634732681040770912302334604295463398291797019930549450030945474374733168446070970324904541276445248191474642667712875189650753238617713762220595100830083829933062035649613082244690758270720225953092264931135339427768665253371095688007277534059471472603726676796130896014271939628371670239967320463468928812665582224879263042260398013528651511967180946193753962766316593116825165299784234442929049815007281405137782566766033978635622714659430760345490286052653384945868761268441937896230613706163934020393875095170834382986066608565577458237512352245546847207028269172874918526788260974424786722257336386365547046462613739616593932951602507974080771159069055558537525991956769306618808334426457958315477538047680863363419722047018422258888581601801310238671019802653939533147361088759009938678756278412736490778205719524787231398381917906532302316232246647107914666411016622903354393698021418442562366661989723010011387330910939045654167744219746777669216350170559598633608124013065267715136335088648696084025547198344971504037926503875125669294113678849094454190822535162156002370949110185680172021234191187637229754951101110168429968638036922587110704766149883820816653491657478879324821567592508436622472434108709774394735950863424585467940388617725251529177189517677616374541696482977924418484766037435992605994464853517710184690954157258819099242379509992476550475012317819632348689220739616581389479859029675157671151844700631413032706273136676566142472713506798055839837074582152295661878312219789157000613525232827703588760971857869023410934484298390280320674429694148891413869944715760541643101552449743549930320740475711022518833661304055741410425403983458448361995132585754792095241780104450556496591033343642443450460123129988165662152489461575060504237223044076769163023966017698051224704840600570362979489086792104404548140591319768792855013541744112230295072132626061558573655375582059650644674813968422158374174374583659824552641901569766853215063887365529543102781511514955836001854188710302015169005722519906532355528242994438223987184123791240366984410674511468550010313264046086622431551513330518170741621779974108506034265513637238454147644835228611384790837651061016280229346517881139789555133017425064417879926208755603949086531511312262560652051253139789304752705236904929625260338883142746154575958818064138579874266333612910871173320579089530553761742061989048766205023621719557541137145349510828573565607381923145056109626614116897932132321840313996253662292436319226733654101558122620672598646450505528278953124603774350884759866490916552812593366764155423493723609401899184383621802219800635458664473422254573791947180808000503992850835438281537270725525414655779481403322221781226897424817252161881324439628748563271940512941071804475510064899762077789121266814748544247306722769492951994595310201626611053706625528499235117868514936292817162816104138100298638813812892779529362240096471191097426045373942108652606)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2218584418816050208647251271237,10170119939399917920396470145451950572379315826,3763492480381408787072150281843,29856974723799454256633254908501621,682521272662714698355162773823690553868639513344777853,682521272395105774584177796786914614829375962750000777,16949807849846022768095921605087410016044850829,31338430788106637799865831270583525347967152234863884853518060,696967412583883564673603673563082477543149,4169488446050004713983294709486,85080734054256347578266549795394035539,422945898267200051589897239849195965368551458117531471702943211461,6302364054268767311772795627003389102541084577931333607367,304675872592813963555413961,304675872881044339707125707,224886768786349069925392334,26566338219360332324816,304674101705382887438458834,3528933422747046644436729844891551558238783275707285080683849177075302469748746633986441115302422812944764992486447504699747274564099692768359843046799526731775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2989122787353412294888082904031598075697979992335236676884989040743075292016754980601865038607835843457818035495438995970798603518512660074313070156600565683458688891655996135800421830214386561512193314170403821596633806356696474681574016118267346872106615272269008097186053152365085400718853582863852472278469524163162366378018349938162534439071689305623513232606434926564832133779700141978224631332353843571583224656072605464776399962531946874195936858628111479182547403358905535560924026773777067688767801025153600439936564243075718273079313642950353786238844714724504474197708855230984709168152371900234400843950583820283564181406545011704625168694633992384430371259612938253409025055572068672489615530871199010905970797043393666635982530242685581140993006708367943268631569727006910866826350167728647802641651922383249280939555149343691436887730674014972430157339759764034947740237791651788584577195101897123735264993540978827278571468279952776813769127136796073228541316715501464319733789826178165381275960295814716669757327895869745282770510682037946573300875407257728411574185109089612115621103975049135203767841710354397958957841777495037822656303183768551939283107169306580635305246744556292028636005545102212116459677605783363754342363175697542684505309141618125345221291705250083957015173905150826449068786742559624475027130791987137153684715348873586724210157226348803149762480632509850340878384114405280442441941665494261687486063890712663849796391620575062479139412515188429414226405521993209580830394448491360670990377290779979851720026767158645816074074645471969497814870649655643304995737741617983868899982498443066227961489960462194340380485154257571179518039900332876942683235311029891269526282752471813198536606111396192221908213949618904410306435987339568564030281874388005151946945772151393122801144528953063372150435367220166965804972314062255644890454666162935268822666513147791736020853992143869176674919399162171885215865395772507204508475050022983253492803379730997021362736161651223599449186420993768629759368277638098585895737748664070583959977895268681431762262436438193145453554106573356765647560391637825057012138281412576510187912609665704282733228271198588836762402141266497367091967031442847412580081244319148514147937926852774118250789227623849574562000896806809452848449339896748368211975272970591645552932751093877463937723288889634175679367440196179526111745020713724843382423011378252276391424061351887473391555446657473921974647900167992384492036113070502675213456218520511818253396548540368497641090828328710972580769296804839723005300995361595974849629904357827695017449761163793732649152640327712509537523353843254260902892186325225051401194221363071827445769637843109451774959998721278402655567032530352758659761382046845277192365454031130317422009657406565139416626977735513347534343491079491557854304337672158510267765676742244029649516443628544256964407223126)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [102283649087,20203142049522704701861909846827074,10385831793732464303987615941828679,36749301304219057397832,31338430794090024477193485965053785360302442292047292324323429,299836627539363550102167656,299838398498852220257050729,275659882034579010687377515,10304702164991035156720726702825580,301050276284162521898295406,297422908529473087269970031,20121943073168304481256468979163249,996463091425552527907647186924701530071170,31436548934595548848260,30992789678531565876379096182628485,745385576194847825272360970181831409308952672137322630,6228816243121226863909629223116287410403103902066188361869,252571494337902819915676777259990655123,760353544321477104084523869471385659248504112051396764,4107749086650343584,996465749881514383550198154024733618610337,304685907909820437703205027,11107099692867270633279416281097954439193305265,4107678717906165942,2436488466673281339729984233752,301050128710209930880229657,1257898209219372878658545164570,275659882106533243115151644,287133369458513521128449748148562960673,22716853391916786698027702912459042,618741051983561578488425215636539430939935721963177373042169028900,6958491358395361057160304187082307336793104681,257528356446190115055903019,297423793973223808626893100,217627899350856430330880301,72450228210301701258760147431847207215,769327164374579959639127673634633428146187943742939456,22717170354137377332263135310160193,769333375756609400691186921440322252943199609094545730,769333376514938183280772073545429540093903157834162499,769333375979720298516037118148572301550342481690632516,769333376247329240898404595847000920822122819762397509,6302292210865442960214705509558175797113180108602177626439,37339525052583531094344,769333375756538615976530039291539348976029057223106889,224886768570308230011298122,372358007833314454061359435,2505890480126024288737435623756,454574852247034997724979533,425564321925098646422987086,1257880076069948437562737533263,160191284693422927431077164956466946384,169496042942964940166221211497315311953,3169263123504034425896656478546,3723877190198438989235613901139,1881891329073755308344841183572,8438482729259723576646547417538901,10142413177599551355144972179087702,10304702149267915897954249730957655,1399406600569848070265815528536964422574424,10385851542738455350496855082738009,26043881727983312981501561618964826,20203696703488673520364641367892315,849412585440368863325766440485143089291612,9817716331555491848114816317956445,6958529483312086994286053343655523115944059231,71786750255154611560057517348058440032,84415389889574636852173257515528233313,83086648671663730686843616574586757474,83086648671663730686843616574586233187,466979008735581115655954979302716304633681298799665508,93911471977828523387815777506826524697177745138021,422945496140316239892110757389666224229171660970357377728127050087,1257893375286981864413713473896,164844068971185809575949916491965309289,1339473700024883159549133969806997539004778,57004273538210231855315483281895929921786895081836,76740315851101324922250327084530728088753134423828063001452912,81853548186593037870064481060550849173017295069553,295005499630151183516180850,3763488853160777663870545043827,2545513032424336043826134098293,3723985993964926137242087629180,1383072378043170102257801987167941849391486,19229992473986149482854914982814081,37192960029470453768579,256315298033210503748821380,57003604401506774526936707316375065249389517939077,28383405287841123713209661448608578598631135136069139980773527186364572071,204721720537254617623095264588381135274,20852783340498275064686309718925740,849404609991016918944994226783648500359598,1047162826570359197823761377230841454377853312126843677631555594144946609155198782905569386937,203122561267631672108392890,310731423748865750737002939,310731423748865750737002940,769331915013371649054751447374643672539191236937785800,3464771154908273439775740970408972795987624050430196350680746634650088,3464762925778131815992453020806429490024436108894265910933452105851376,310731423460564987855544818,4468072241212072436,3464772800211963505450870842534629370592167307882625629568828605080063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1671168362291278077048066762308979426424362882860981910867838274861604949673721000034232749007391040203879271906983570102477002876149807118505945309515533069915885261361960241407687607752503267351221708491503631681521342694384908935122052511591476884276356149465138932166807808111136271335440116358831449890180730185036235755487462500147840858057815787283165752655723185509424819010072492140058629102440548355643272748211387141143078726168813789177134863092856680243907989199721966322379047749859341555072501615304909059735863307207718966449622241916728881682863185903235827562766297974223561439899008095988422854083294319094235698115736675289697009615256803181247708912820960949103692954907082131833014575162038812745073029179038719455039510405960476845266381511549029314367955758685385964233578610922462635443331773453197570428018361788348526644957650993663975749256881460046595868609669365735006891135855128027468478780044385217418596935370207059516026674668421720376052404170376096347295886563653100452536509199078047880414812936962486671129756141744726557118275575397449324145871278815385064729761786705128884938715290326777552821156503183128813393259560319531943714582617289149391138128587358920954497146736495343581061181769512051723453345748337838533464285226667553986502743478278667376435365627898291818217617885651946373599041668170579868353115708490516556578433226662329774570917730483809087651791449357126359473002122317322253466247755546319017569041253113163933413241924239730183249258131910094196755353022874720927315128567398343874423836205771962960632205192813989473524116441650281311284208358769119845421605929348469702917401347758745111564328667121229909348715458690787372661820685933817780119917668968476972354421490953356444431881251139046408305843617222305335929509117156712371820131616260930803252812240366407022921418523128558532180355026190454940731946711982200131080576191666333555894370445530606146026298518587839611354562857727489182833191070542068142332305537554966383456128822609600749025505970040193096961295355741860283123801334973885073337849125832735304369207758104147293378755455420111213161985772845242265397382992971547299323045864798524268810305078167648026288499742049815937724468432840558342103409727662908136462998780569116466970191574171843492380737592925579713181252255258868765366750745353691564485116491818105355890624256651537571524085572329249698877325068918292483037764568485764869379451220297797998864088751753226380838921021868189407252198569234934139124627861704161268508640066046620706648973311447935346890794045588413437430113444049468547737698341563227589114563944035814935904999031900420020997195977995715289042276648238697580117888625066444338904277594967963133879098670750688585460984715742450532871299679636892484022179784710709767596640074501260254619072192060501824096411223778782822280100336564474515532260560845156944934038181589055176543324465134860066180436303500603842358972325814605374663172324787094746333334249240167128700749075708350968832669735106468652198643146167158302550676004676600654660771619588556324189355317834471416752282063061909008033361852565377744022084829162733208761439048890713376427457643615065891170143347637796774832667648842980791470835495420101662115124785379734247318897335777886792)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974733472189105285962174603832,682521272662714714306142141879373207624874958058562142,301058835699517911549026982,2476177510334555939558418129653,29856974723800044444341829394277110,270825949931773150164198140,51628377710591225189042725928569010609076120958501636105184009,20447046011898444968406301624443708,1267801731894731082500184089407,51628966284663177819208512931212213293193747396465867730330592,32321992601750800540641,2387034943335700335698604073955,3464771149885390413315891462679840843741795587147850905155236147373037,127827493559367302392792769579890291092033495078510853983932284542947923919261115726046200,284079085239307078291059745564279231033952682460819456031932801343102682571775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1776757207599810012207775408863266959038411855383354360949712482706823177212204015180042083817068464688979820126305589752601446527999249524093261124271792810523033693704011586712630660453054284538502137885589787585635824611216803761524680913766461524020799544213593516850311312765843824733032224837184784312726678258766607647821970130287598241081617442494770054133344113326545705906874488896301716793570410840430103412910463075505231671001124728156295323984091011354540660048975456982350853706908234919726305631386190158554323332560176067855576145944834573690401760331081356690609135278440916078189875283400096743669540746372641428929243970406594229667509281449351710178641287994299678875753738463086055437541051997295831136770453045505834162280178099250842148096916861372538910540560418446235660430053434547974034413362601236960309308579167957080799068532370515305502934513669979378703064213027041084087194577026633141021697602565494153268195998548240514793250825943123044621229328484186055688932897636469063956860435720711234213967942676702344897322762364636277728926428216572493223669631324992696824236322352572868751236809095027885181598108659915687725253119378072955749001357696270877973755708899498390711594633860087165417234520166025490092321817840684468883532607788361985147627691813537301696516341541497451728542536891177443270589744030085881284872699498975882243973112759053108433633374692858809811072492720682160057026004804909901914193063718975678428508120811689576338010234253125455633160405157602024346113061313633221042848618877110357695898950068714606731313893668317164536081123380796280181339499555831091955967708585978111747055036585178441405369570049906143704869387503450079744438745597032163774192054516878403457078555150264586090205198084617441814854898985525499293924326792107208579864169082654743713048527970042138646745101704633223864987041204751294390699408822306358836253601061316769278052370745824652048646849564897084355083392550006109922978736412232035605865209638809127849634830432449223303365939062593112832446404511980354325662973411213177914196539209041740247785626334906120664662881086979512847935365054860176732648201609778203277183822823374765910910926122279044402234153166651722552655159330472094504173161768168843096761591846575142872881663608007064889062389961869498979543477191781411028861814652612260549305982529262974312384205194288485127051055850463398580549463266056521536309676521845447567927736014048664294047548112094200569178216450672182668344262231070311053179333734146923402244990772275481170082539605685175425747097075080465938316567705224774146902742097802803847173705125913372980574360465518238643423675519875227204785443111255883446274619540478375589731935332076594500690184244587048443446068202337399908327113293314726559842521380310407286654993334504899543370145894827485873158512703717868785820918861663396)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1241453764697086531878890764729037181822186,6958447802918307437370203529830940570388997380,769322778442371266917030850131144005177895458282808653,3109852884902137712962876286288,769333375756680179423506476640722634861545416882529618,307091951777225333433181582,10304583298561663710102259663938961,6302292201000039277504010415549291123408793521668001506730,769333010381129283250800488373964293278266567473112494,3464767863899158758440945055074001164659704643165583754367797822367160,1838069176385214746567266110511634455168342178454204142665895661392800284486280677,127827432821308074230828954633179276081276855593530323475098354880079793784953396706289151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29920440454207819746945673570804767232153135300320592507429779512241811109859396464707992908783007781341201202319105524841058441961618619905688372436962111441863782752388950438706805349829694103260184860751514488661703255978646422155909809225197830692453661033890171827703984427021354688024128249680672286397960189746063294843798471520682054808590769415557307364247911558448681938016989460505152025337357675359807691447910265251027546979545166272385218711503238442242579900563277838143438534340347703549363669868864051378199382641771657121150203301091093833388567096223175015468953892441692537118385160681141485784745113881569368079203055568541135213760972778165037990703516551325604564753645854235293205634033303034433784176087460419598224092920558534566623368673504725769083066493555845849118785508086119739346160827718602397417197227910989478471995748209932473721659130241554982817503019451487000288748276774741593451706065499046105908308110985964504301262542234006271829879903927568164787565387241224935954795906935743047273991249404480358023380219995031826499410758126835855894043145262052195329830727776599976729175405016309348644999679534345155624455857560199100762377230638099866327658520788590333361370286594804190458043228245280632693757458933095487030038812950012441449909545026045906891054848264545225440606504303624204718440180700487230195951298343642639501290366864348868385623555820119523794470146275854461434685579080272505107219632584193569330285449461400350507909471468189725473163321982547798556590828476901448076051609677211442563711508048267610593128127838864800068809008659857971433489829096533117295355613213821959169359029762529186811029809002756178204875130589441559530761552626402287584628677534475092922008605453229265832271754905406903394750807478412760523821904045250976401863602681091878672634967586590911505619917818015167441274398341826872590786000073905743785277046198303630969827818370466773947410107277023488561945389246565772757354533880280773120960472089165945574261098071877732000153938645227535555341081927736336206088879415741604627041703736910189144812255066894301233086944399860757481509074551355943824991928773417173135336220430362798940468387949635554225469479873282162361757261451631573245611275602117905753107022884630430720329679784743792648623690051765184169249509298973200097625643874588114021422229385786372456723897881766324093719953672051373774652704076144258860776302024849767119370287212995038698089770066485493350265728767184111416550272966634776082104146666543537015342848645723315933061283813496890510549949417445078672402434502907210072732269801962956430848457000777532390849393505600819048985109829616167929752771947156122076769859251980018937325555683014749985180827912095966693846863582268250607639936667186779222972768527492655375609585410920623861100260834035404793662814439312999335816073707708790446415453527211017904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93911471977828523793582867447649198416226448975516,3723878398533872721526152504990,299846662856438196119316128,299847253152257350917990052,2525695110135119783458046682789,301050276302181319259104936,73922975527953846867534681365124017366483896752391221005199020,3783299521305122776650426033838,28383418785915007419083779891367504520706665608069363132341958587882284721,270830672514492581113636531,307093723817687866930767540,3723878398533872699523302991541,84416119897888222538150001747999336120,167502525319324692124102191981284435643,297423793991242609478182588,114733454310287781233566183637665365503833002551043,270826835195344703128053529,6302385000508270849463404524178867949717119133734453258226,93181881091957907349948889144945985630506117375991,379619974628471217819822072,6302385010740209607474421462943813360824096419655713695741,1047162329793661496283972650083271107334416746641458159170953312204850675267823427039987116031]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 546972450882064137499820196480794678698495900367480531123750503261150358962947087130070375931405965555382784375845001424692732758539889196487916193901027063373322830212239756471812233925936319065279271816031487776554422647658910411296920967995448920318196423704871199357134408343224908986587046931258013687153124756568818526269790224433351300755074899953506279772978651081862320934463685927538709976957330412346596167134881311268334662848961525148422706602834968202043590385601519534336276102042470018534590334502909576302114975938969281951611146249859145558981080188278034036861724137780352854692414234885676277905213912655564587107380484444653296553517319397106006954153731283389243697494232725481363430184426072226211188464271310743763508020023516597003208109983393620982964741774692444425923907618858264494086762565165420827888549198462668776584117258635842632948494440127387924428188554769982485948700594516340348513335086753852965088198341690442693781341940780182636027463514924536041404726815354974260616322102633723369157668980062757295354594021726354208476901525783418953028874349451276673554963240634787541791754997982215660347619579223119805541992370608905232506706146567592084634628893854405556642003635518568117983045218936974471847550003787079597370379789983357374638357822489588116626714275504188912552987094284527372365518327898548698052499240329386070328415741157409697338196165290325222177835727890607305424003116920951674059175942867362136958690636581747230889343600300660438203854930107125729775237231946998718322182309068914891666311277283862209729479754608780222862186752930685812522733287400233420879600836534039338266870809027566904614714985433658332517251373942027507480857718845448428832600024207937534243369441945588986690380344856045937067472488141749517685360378584267286234260639830207371200123227117932458752554793212718046301415964041419780427120462621032052836607531000050961459276937994501241953742312927300503784312216467305550488478819803827818886451166755173767684954342153035362039965299734668363868266989463678155227649632399386889023441686442473551642318380603990038095626274502586280090307938179838064241164718391174678460615566460546108393388765994757070772300835027445509650345262284398716036706701330773484958294061191911156482203594036942940976415540195646135539101144719202123049729143006486751087306369114228552812779541991234705878540999735846144852086535452326472840833034141641071315405661884865639985713604302258063764892617278481956412082910692541583728182712715546221170370228311916832871299870058638174774451456107838137068585252485125999807622261270886807654510489457099654360549869243548611456096558114903410927136264725597943294370029899773697327988076622669308564560805842580886595051578971763948587991261728857642766957479896642214574473819117766985188548722903902391093207549820487734512460040072093947415105748756291675661935235604764953721416530989581603217376532)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769334106507357281428638247580428216301924678386985061,2047347418577496177410013833326671870896231,308310325320554328553400425,1017791214227927064858658581561290757905919002899261550,31140950614475461437557,20690147664607154918396022307563639,3464772801015015646883960658738029268406014591319121653153695590656123,2069065681615862216261681366424210197325948,279289906697023172663289983,3109856503562993133414639052929,23204007592447390921342438517287057,24015403004543193405104728184105108,232513542619161862134478395000790712058697548680217874881185332263753953192097,1372180687415907877880645156710683899439266,14318407026049481629844376046253218470037203108,310731128745075759459641509,1388518230497209830032462206716756895017126,93912765622524450502445931227594882050177889085618,37634745028553745442995,11463802731668520921367863776692289918815054005,93912765660636075597591039135492838082535928768694,93912765595280592770522982446928484253082785294519,276870726549887625942935736,228514579497248373164878009,218839925989115193715468475,284125167019377330106542268,305886127100489819698899134,305886127208576210755791040,228513103577578491305928897,228512217863613990256388290,226094956790444053603690691,226094366350518506822183108,93912765655191557726856023720078844363627637385413,18580925650067413575018787327846599,489637979093079932081940684,14686128543952392512581696410757327,2268127411224184533964024588497,18580549281233080221685624165247186,2505813108578240876911889623251,2505816735651063798760880351444,103688383868510519934132201665868212439,93912765595280592770522982446928322123496199956696,12657233855728945638843095019825374,12657273474646496525424750948919519,12657273474646496777626333840222432,103688384304304099831715761307719182561,479966573761269555174189283,478757648013721317204175076,484802277111794463077705957,475130870554877429680056551,1173454295151523350100478523366777042496066814380746985,4040824899104121039880813684970,12657273474646496345280767196276971,103689601367738284494538955503528749293,12657273489155673152846862868162798,6958529483311032279276102957062569783102154992,103690169502959135913227271579154295026,849427873753127695421564351178682978412787,73926408401774101725068246351558930415994308334861121489873142,103688059746094045972994596294829058295,103688952370260766705426626351935138044,939907785061294118530882135448739313429051478240995581,8337242716933818750070821480132316896531652556224672704767,15878980009228205881212019867121577885512050944,103689925836745323293311094209580509443,2416734624242149630103517407493,12657273481902561029092044146878726,10304583307029900516083010196449544,1257883702847407281449993218314,137388112438585531025550765166691863479067818993936,103688384165634261921698070579078375698,20284261783209694594399152429213971,270822703088575216857524500,9991746640933647554178004317528163548652251415,19797493857452180176906481600178457,85080734083975371739830841334800853274,2456351122465134907082534693150,36749301304219056384288,37634672962161467304225,301058836402119036642306340,280504588657459513487665445,93912765709636736434206177874218781552710551218471,25962752021863399948954746429090088,301058836456188620181383465,2773053392567967126222205528362,30505942512520507894598563736070443,34387865828215995050284,3763488853161065929439658780973,93912810332915841398596385858113188445486723246382,466978643360362341055538864930029796101881196975008073,64482214517931548247917880312437013380626352456069449046174071,1137456038509929204938719513348626759124002508783102332,3783299521305122719464814520707,59460533084716468499094977858665441810353019211620754162592134,33945864616753132087689,36750364191107796838795,1143442349216447476315107234098454586197524804849772941,2931576218994883743416842463635,301056327482821820817910164,34536232493501968689557,218839925862992413916539292,1143442349216447476315512951626051184981498934533695902,41525138990643199313694232953701500056622062753708744126564574648277805479,939907784882942610096387956626444517664911505351649706,3109849254287756101743765596588,93912765595297873464783499402906202034455591135662,2103086490134220240530683953102835638056303816635119018701379093801396,3644650234838872595242509937078,11374735895722963370158147008062692242846788025,57451860508437720357186350949045478450300972969579536705989053,63076143708250651719332845996402503101909057922306007238584770,6958529483311032249561914793942660736839723459,849427873185150905510389067467705453259204,36749301304219056875974,406213244093423620266142163,1361294976367129029654307263697709274376661,301056917940763950630971863,6302385000508270849459416272165150063414459826715522640344,1792736673555257954053372389850,301056475002605855333820891,19797483953931865767741502608255452,32174923050122514115040,304675872178458608581356001,270832296386490006026201570,11107110614473479485845602284743744327089269219,28383391812806915868839961345905859662553302405932519646511353417543068133,297423793991242603572079078,142243623358560248810873868193979312615,19148892559436278196838612664723946,257525109368818199826409964,1399409924938080167488070440100663796705774,3050424504739119251528302045680,27009258244327043115506,696981371668389068341547059902327607142903,9220415122702263013689974118373294744752766679545721465341,75529913572210645024305326269798213452335265471953579660159487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5440673347987631878842426582701288451675535145126092741569452691912829434723595716018561986328603201424993977177888019372390003628264381676783332654846188317598813932225653158871798208453576823864712439045380453152850872533230015500713853924354791178177024596723108675821657420470474917909836275170751946551019213962697699415397324496660747300754979583812548194978016802387838283428423334282812407775931184747117700115212714198648357751641484889802398466125776606894383077432830056099972331194400952511368290950353730927408523112210505888282195961332636794934731500775528081215326997908437471206309329979509687593032958446861306970028454503416702110839442701523341543240684643295165206784703568794246358831407191814582245844308033046325359771496703975405985735853598930937765861654675823583745828363516772057268976552088964407268157739932502907476648432857629428284000968361011423197080055644051336352341969170012423319148125310309830198000176151957750077278645018518796250652881818149493664499579531380157382292609706793358038527652900335749755241464208425726051580407937445626682348972221964678098644071092704036663629049226729752483554627175979918403177107034694317122695367149700676271955562666686538012122222586975629722398928420614575092416529635359208837509955801417204561741572348043564107370668773430960787003986723983637722133281049878704755874830722241694950024576700485905295788548280236575419122087777016591874552758489491882006597762687390756196609883176142845725045682468225091538206539523209027302036949646659510003553351461624091019969282026117321583459842293514642350642662765084637103268104754249373538889366514864255252873810459032673504422459051956837334977755647575273809046590894591116806187534952277826078907490199521617508903560262924497345904059776553983923888785475123316815749715462845677028225325266132367734128854193779920945214541683213368380591268619421856045443658972726509111412069681342789512397965209452679825487067908416933092065605963803550659806454553324228598947834743368945513412811990312742225124241222232794423684248940324917597662321777439698806773475035971892353713259915251189702441344360163962219628909052918424581540748821827266257162467107296554342891403651902508880042158884334259913994084809319557008521641165515007720977129594660297254551645342970037705853086536568967871896764419501088519317101453952783627374949966384421110282100845512233737475506565820190442203528481842541042331343309693210033849698210595359251969603526723744509688881887871960733300185786209998127502855112325600466942946979124720110610611409319848548070560796360122974090381426275031150933662925154951139274403915868496453645757155627165939368635482694408550940021999621376417828091504177019897806339951590467471618449758891645562068504650955098726398292722607020812404617411835902179959084090971546091858645999077558448988262655829177128643163831702403947913230689925483471543840638169278507344459957410016960509895235972858220873083057745491791440444445981948096562774579342458099164367543951236217358633057177627551245751902256023986517659858503172837886327309958823374267461364918681574257087197291578602007029677249209911138706003602601046952829048779584943696856508642143296225217680911743243236419588797024074231522615096366467748683756522312984315205591061639414337093997626277706614081506880420437916339007132443186432587105464553311548156325010954019474058817023053895086120600168969451667068002763721639255549804048270897507773686361991448057945436756885819109408818574247345974492529781)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20690216989249354899680421005208072,6302379023333376872100549930308242713236504903107797199376,2466202654098441444616005626385,152368504221229944149582718458411855088665158887966,30830530399284500495442688662481441,310731423460564987855546915,25680714168521618991655,3763492480381408793662777600554,257527913382010391804914219,139580364894585873573671014601460907407212316338737,162184396312374597518346072407617186356,308312834077754950122187318,264782796915679820830583355,849429868568241241401158097041996718680638,153841647000002974924865668144292471761146500491841,1355837829613103192037472309495327957592643,132938216032259356837265275783794797126,165507466361258009233949853438532528714,1355837163701031084945828950459173735115341,1328614574590972702870291025174223205050958,1101538174270819592625854909522506370946814844176837199,155538256432491270353010138703412996688,20284826335856732030056890752543313,1792733045892301342635363019347,310731423892980938812467798,310731423965038532850395735,2367224277700580852878193601112,310731128745075759459641945,288958509042536836466879066,1219707598580614627306660687926477919758939,310731423965038532850395740,1742361375101885261485782379882252998781534,93912810332905204978432154826146194020880257788511,1399409924938080157815483147394946203953760,11374735860498096943469371731747752584695130721,886030987766058300730761457712697221539180645504854626,305894244352561382026783331,297422760919493896913398373,9318494837317679922400987835405417444079353230582767987305,2367219441554580536592465537642,422945295272982883286666151813688309331571720378575952254505724656,25475885056066154050721314153540337,6302292200999905391353749243870201296289350863698575371044,36750094003724708785032,61389848875084102035766881090906121824637765528461,6302292200999905391353749243790963462368529609071633771455,93911471977828523387815777506826560739168903637953,11463802731668520921364230652688747363503582146,1499405703259668047338297752031686946191900921650628757524026324041396277059070436280204012491,9735465323268744788859356082525084869592621416900163578832,3624840776063483376188650925009,145066526771815877383332848498838626150666077875157,7284828088234227213618547576209488042445511179268589414867003529924735635791230197053217632506161441616243683,279810931466726422837532047846871837671,2773092081736095763897082096617,12133042793893494673844923472886201235487730666,19127145681902577422929115571277810494646544943399713242044890439660031344748812576794525600497272884770091211358308254891820025312259058,19126984865700691450976466027255773420931282366982146621284797660938120555195303942520683153658200267982734704210879452924562057902435327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 48885569378563454723223917860262186835454904644074226532593436704721384181070284501408319150505005675464711101826539572885736341686858496545910237368967225484032005630930905196639467458958909595273490548145482844777047941006708280073648006049998419143702773020878534712729011812729577152616544694898397899912241688404729360844104170533307083739599079873085800424241465458228593493879121426493383876158960137553160853889026963756203973872571195520343147968517183376031476049551882710222703405739931566266714507968453861331953524770949569293619940387685045822291103635683359955040215108925395787382784416077506546401592961026298299387725146682277073496609182658777740490042576676066412241683276117800017413859023088264132839338030659518652648471469516586068917264130724461764913006814131058861670107161787977650318567754976808827908590495835084700216749602759798810506279673572342839223055271162864280249445054545144600720906251023335325952017477737347201942277380439216094252571793806611075795580693725522101076813334799950545340183702402480436818354050004324277252860700158260610357375933094191407019833957225693263402157719155084752256727273434554084254023252350129803898780055927455624754758152174497129194018043773771259245695416715516078293693652855048432711549549687180613320584573200238596183253994542958345483446696444890773288864809852042117138176474758135039246936659635204861893533227804938096176028270066564441478953604317252131813890716135031825337947029816642732505339115945126101190559357658370337124864916950297798948569481623660520328882565677357384144479011149426026181599865896545709301130274888925902876201110977169501325931262616281983901210196327925819936003858216183791987987414378828196504939758312186497450620045038891860194643114929257305753842091448750523510988980209481815119665969674139522845150102988643581353221269132961043663608272458280142654939491006352859610617398073468326043348302659059664933274740801009080930788335266688079101119170617444766127354002975709777383103714980756637846695141603528576132153713176478432946260162923326149710538368701590643213763918721122233272168575869417694500864762164937390978146793299802753695496347675839984329848357695760988399507554672825726141334946952259975349707899213404677890561691939530632254013480712751192120821790781977060999281251657643026464685760860816493641790755704847583477797558017029985358065641287535596645339566051520328264761994284218664606889194607093969977364316206807459525354163156614726817025670631731371612035281698403123136535505043441661034024950170889078555666396612254793967090182937658098375367055849017120875609830081537411630759835980432561338913598263809824678635168787685884983135724075232825543342893793991583617447522545976921069809515843887621394294953615956343961576438741188971539380065413412510456603043141527901988030515847758556117180564094456473164350479758881582396029397359049006637879451798305096775655373497606646739191531323637655400576177704609063995685642380041241291251669872115656840894138221754757058453330448)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28383000808003156998837695433174184568554545669360637600264091060233088369,57454901129252950582087701151413736621777381281056504886668663,100623079672960755148106437657194959613830671380867056608009637625702632036419545114236680841854102928,5931890845475355982299485325961132629868259193290378650762484154516846263552016231890253285731124610096318803690684828693596229868509955414945835357613114699203,15603719709787537199969460722878943549761896621111125800288217899904498638905777368565,7927155534801419411860262306174156518258195308710452112044640536545377095881613435977997862643834770121993723,207401761434302769225479541075854536545373581309988272302380388753336310834273098100026879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 560201492351549448924697273516700216717451991794353886263865656576955751042168123714641446557168487219532384013595472906124733586149024508944410975577838500834558909799463237553680969525707171842676619290597858108730474830591765458337625334138090423237499775138581154167967664547180037638596808223769870061882180659814061982788480846477036976815828252566339684248426830562112141066956803081064989202169362832747259696935020264029227556547228408341813160644961128657472122924368742304846948201639693328510024223501960254414240983425751034285785411382841960706473071234831877903218236618983315260162869635101990378101448956914838568415335687808547860006579072863733875271998802868220538681622531301025335691794023226686709491610542654654822024827783726326550144264548159622639187248480945398858868753694315566520315180541180220662999838359991348569862248826108971915698077961490252174478739753131555182659988476475277173460954649210568796562654624355413774945680294733546986690987697613010978049450672779656317338023270588584522735384580693644362340466353172406341147156136753740283596692017619685780599335085377071049768183624185540569990763893879579098808971864092871210266979062146395784332478935735176461441016380956688832976828704506610115258037645469184362648603105341537330753864221447203045280023999677482378808520946440667575425067622216268367954582795247614338939326302403202670061835126063550568263383944589142649353943562113423901433833563732807137456083869018018203809801119774955657883360150711288465464607444746066812863563179227550640385304155145525653599014449136161343989524194292429990629950157392147088660637806405505941317045105555258056158654215211934003819523196302458739136628694612735082995631205970487927841048943827433446046085680500239235039306555979703917288219665313775372026519575629002118658430742560939295704533759025793904063859865528140297807227737657402035255595579124516131600329682640190238796710309756955354657751786311635489853673181220362445423704716703677061631637953865826435209730396493161307851637464925661386933554270058781514637768727492654287747985985107556613615289143611412510458778518779147217344030758875766137024562920537754104667435804922666858827544346433521774426072500802486668334597465375355819555949548744664935642595156647822768357551736435884825083821115059125080513176797431297420757784857616281471617748453987372838658971194350987661329920287799660971162374022699124406718057524975283290891545475003727644082630074989046994637309674077032027131126549122445671856097821025779946316451331942073622119655135585364922452654789375258683428346398475964193832801229146001572996669697108707971880250097897681733739853335326132454333458991588887125874599997301560888767629501478079121599892389920832007452363024460388185499550386503904)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1355837161834989979078325829782058373623470,93912587189319004525666610438723570009280466530219,1388518230497150404073249556168213753900972,218839483141150066235813805,2079954714274128687559286910703878406123440,256724425065185491480171003829978603292744987047874060924314595260,14317927847324904284664642995335456950452105150,163511271291118902776938442394581217215,3723869935610359491758892265408,20690217018264165100455449343176641,165507547560193260599097683568646565827,6302385009644083379478902892541896397246055160612335267838,2466235299523312100852093399039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2242560309822287534321352328338714199453314448028108599551559562063414567488755330711414524056457803000126352656778324866904027925985564474201327095379154263412679557121998255189602827579529645032043967174705176547618053874437612945701674938087103030697820830861857906952484742294374292648824024261740011808622467777179646504983296915576782335822775644256592329441493044069386958415666070480854925894651397927393457918521894572282557379700238011606189425603196089814563689540286004828383928912235485433007114694724357159653037615661042485959881650603348700577313277005896742034141787079381818270370088582148446289998997896250945815282898977728527222907060523352417403298728399249431878402231403530389427315385641412683885325683397581084888620745284239400019743133950542137029947948836368485820521064769663525212326525060107270760471227362053698668952473375793248617817393132074553578182250518751196433090710545163361599042655149834567509946548284651378819040073366324376745167378422027052685127846109213925100835885811824080194764338362121327694423712483915231526784646863464611767853856293827051278333630078709990747779625349186623727321750960001178743565447042890378875761593842770386906813845767289915024626029478116734852363969395125224510491408137534687098875871232664653914613205584655805348613249284139270812194607807022738611724392483446880650542727995202368315379564320629969653734471900184134626469769708625549382476235139048048500020389627248030353376076789847214149776066238820264620313632778205866448129007376288327503483704605216359493531961618276901535380740141490198849366261092717271167806257569086777817729895557359298597561124469109138150985297496327601303222122707726727663591673828393559287084668548122603514594672693945754290674719652627253896746047983204899430029874121507950608058490779750169138492395025625338316799409385863292614201458575549527164713505005770766172509515798311576731558355740512156013619590329224492244620746100070027486473268580286318935068234973994257030013084612341209743478184072244436112178488706710714776056420463553530393445671960174847837903354665293508311718570911424234051400173987226509084269280782972292413244891028741942194973514185884076673350633151536518272826009827293569250893915082423355171372906426170978204945615020617054065646679614113934518395123562453176150953358913938491784965778028543074011066109735184594840649179735272181441897430921305178317906400209975910023215572433652407595276984909263338576739240172359955637411030570374782347023884845208273476161797585771713960177749873563754579272242949648813608024786581791664041714164569985008932174637299704688535061376279784651552844642977149540804246108465430327710577007248728186099901345722936937658567017664661703731819505664942588616116531489716010361838168205691051308271866722532034642129740124498035044)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1742361375101885261485782379910840301105339,769334107622568771909045763241278960154991917846638875,93911471977831183060870817794257145566659244601659,93911471977828523387815777506826560706180065145150,93912542587828607464291567089744965109545029218813,769322778442371263592986958332680542374570262325506559]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1575775362782197257931024854204359666955601086252705615667408358340152363722031986225518684373791839679263613722903803427105079118645019242444385103122184208369451301667324665962229526116480667931188797802169911581362742854538054978985078673806665608310386673171945560962768430925542814896114898280305873059173806058675398232850293444515049626651464012910422200490896133147041041555687898012136394042011818538210763283762196338321031592577547002373280412212501196391186149631247080886572031272861535561747141672449317594188430049110347014004211724072773338715351660578115522987866615048741972739287733382374639442921641227664209740918939388178516360379424271525784557520179793590072747953386777356452041654424633811285572809239392663587860486094227725293133082163148206872627692568940479840991038679000997956378916229718438937349519061117902315975546820564212314675606119849197237002652915431790997296378305066593961013645750301826193377242739972284667381902285900352616877632890458045084741030242769648595775235147382202588263587580084619694794443705518347931269741265732788767949082141400150379337363563726921853169418136346481396143013411499826690194718550338398380211532708322054429682451399981605798179645774919448810437549344383224762965008326076259529465065867619632867677131072440605067236288599689333560608744048199288700680886867085218288118683775871199906528787275925996193359648510543473352246772633258128700046399622618028587416394159663035696146316745813131956315035229337779461257735855066588405796279673776497538134381220988391098656273409391367551196637347139077141131118178479885799491016795240950818574164748540150669724156997979025868492530149194392511799430621055339883133787452101911852985575963550686705029257956433110786960390132562861168221411099349631436998344052860578438261115069278737845897104818986998640275695228890863392646008235088042064396832762377132279543580236299340368045008274261043201927781555822357443212496651890642113817112541433404323841992469042649567766960783108708934854370648714714609104842627135873168136898154617536668601528050906283959945598826878065685603490851959365768327136445214515882619691960445769793886936210383904216329129570201285825839468097197620373778014380895604208619188349725495584799825981530647801848021945810370147457082748510209576020910207439378810622800241035948989567283537033060865910213582712127495560586693070792375817298993675326981095550833041375093398176075464967387186512904863127220632177608463389213937079431112022543026839507243829508453498334932953938194215680877173958841567610980640674418478723449032633020087487643514865119864398727040667074405708911184470478524305120088510468049960326730697034522708517443159943172566044058529095573278427289414649052557549662882083908851204615702612480304301627383947196761645358003323123142340428039241)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11463802731668520921364230652688767158470980444,11463802731668521040220987880465327971703337822,20527620985475162873190742685004644,769322778442371271569328805615795951712584645068338023,11463802731668520921364230652688747363503584104,769322778442371267581644818261048333199354836133229417,93911471977828523955842140643738558298238254724070,6302379023333376872097890257124442150183114511795474019316,2379065198258077730814165137172633345637681587169605260024370214874258338147611647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2128590544673238911596125697403738125053521729468126554408071645928795510584856057089096214172838998579452516012888124942721824338137448282158097891165869049807054529628605806221485483480690963875421335970965577462901691797374398614572444387652589306865447543977472674924141448432460422092860714941817257447813901320078420498568132457190506847785662352812881470713676152937761420181419003647427276478079811468966396653220588249006070601736059273380195823626475830125288855186180173557687960802430184726563189969753041343348687927272243689162893439364810660790830194538618683383123719523135087530139216686464167132699368160090600756673384702011609812670513130116077415846634687432957179398518829908856300729212327824066077538446911014576031444541780108214474715752202458918703706337139918279823057427869184190688015195486721827707405323079523403738241938896447719157081008016346044968496304105516261808368841268847338328394652828252260739185815398081917570469585565866829957323172724152298343685066275471380357412833820636659117108129696304733034536197187340048922055928569162569153468367776795794373240117141778629276939176566666518946810589836190523305738512031285829954199280657007935888573251243465084787411472065554790698432668698193111247286579112527167060632435774043038493578596578353476519616579143473327216906484545373096829040177810742038097490476713461349199928336211743669971254343894232393622058952014665687426995134306363678212295607214223900849013962378641610450913068047706661404313263583205304682932460801521258085948208746404612708466835061676164704624577506668126291017521131644649424365051978498180511330057011407015739324307751556802107665115648239613255127206196203787649819533364370732282871989990616114268847617036307982582706609999414514561320756645549018009492051497514445755020589529807324048902649882677943592530863056427551346736420280720017512938880015893583669159333751368352347108150069360722093471105042713692535618402861214789748919397338174232208607303061453203013403997615228579193011588350587721520088915713115195678594172626468702089759406252420941057438924194353559672281380938427750820212764259028209829537758128558182856449080488243673820353484992320484931428902306071966261703652908311116110514501699334880342004541986871289730124805975007792318494922472145221916667458435406806037807587928479740171773437025258674627141991342177009042779924595029365495624108372867271296616420051414207935513319600304394011046909483756551715398571308321115271371040942497530988042251683509674116166264079591317227450817210247257357883024030758483039492393077994110444913582381821366672269521633718464256567093262998244437519947708475340615204647478917830494708996789383228643047727770870780712322525709047768063217689306449072428802868513999430931481425917755164166532070149869735564588739346761379086462074123291325136933529114)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1399389981893129995283719562095794355844167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 72 s18 13312 (Replay.Compact.unpack 72 13312 5420930009296159785129811824933395014350221350162821806183475858113410696520531875776112092995453254481939015479393847129735550413712862071563002966866320789522049866849414777224645734437189539706062347050790730204908677717724881513898443280998923205458140845896764689026563735957499282005506212465856998944946763513148769712134419829001772253849374093797855038461708388226496243236108685951078035467189113726131809825)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971885992201677306595081467905938132417141751131668480 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13383
  rw [show get s19 13383 = 231584178501592337520581971885992201677306595081467905938132417141751131668480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (231584178501592337520581971885992201677306595081467905938132417141751131668480 : Nat).testBit i → i=28 ∨ i=44 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971885992201677306595081467905938132417141751131668480 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971885992201677306595081467905938132417141751131668480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971885992201677306595081467905938132417141751131668480 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
