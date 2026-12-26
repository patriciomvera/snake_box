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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42333143965709)) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015053) (leaf 97317584773261)))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431767) (.fork (leaf 86441664369572614550798358) (leaf 105014166282395))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465))) (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 56628003282983) (leaf 100617059360931)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 26940786647049)) (.fork (leaf 57728185999397) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747488291))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915728511141) (leaf 130304007577765))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403519221927) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (leaf 62125695688745) (.fork (leaf 62125695639569) (leaf 97318524526737))) (.fork (.fork (leaf 132503030833297) (leaf 8855301943827497287824)) (.fork (leaf 1466419) (leaf 63225878454323))))) (.fork (.fork (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 134702322458773)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 101717107957927))))) (.fork (.fork (.fork (leaf 105015777091751) (.fork (leaf 105015777091735) (leaf 101717107859607))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 136901614297241))) (.fork (.fork (leaf 136901614280857) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (leaf 68723570810909)))) (.fork (.fork (.fork (leaf 95509714830349899919687724) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401697948)) (.fork (leaf 9298023808193998979228) (leaf 1564735))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576148511) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 51132458688525) (leaf 59928551710733)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 121509793849485))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 8855446076609906966728)) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 51133398294557))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 52232909938719) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 132506789388489) (leaf 136904835899593))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (.fork (leaf 68726792429645) (leaf 110016824868412175078228012)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735727))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 62129856946257) (leaf 62129722499121)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347177) (leaf 141303419314353)) (.fork (leaf 114) (leaf 242))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956283577)) (.fork (leaf 141303956185305) (leaf 141303956185273))))) (.fork (.fork (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 141304224719085))))) (.fork (.fork (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 141304358985919) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358756543))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3244301) (leaf 3293453)) (.fork (leaf 3244303) (leaf 3326223))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3178773))))) (.fork (.fork (.fork (leaf 3277077) (.fork (leaf 3162391) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3326235)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3490079))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3309861) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3195179)))) (.fork (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3211577)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3309885))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3424599))) (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3457387) (leaf 3178861))) (.fork (.fork (leaf 3309933) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11275395112)) (.fork (leaf 12080701492) (leaf 12483354682))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 15301927012) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 10604339230) (leaf 11275427880)) (.fork (leaf 12080734260) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 15301959780) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 92368640737296)) (.fork (leaf 105562780467216) (leaf 92369177608216))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 125354526933016))) (.fork (.fork (leaf 105563719991326) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13892911144)) (.fork (leaf 125355600674856) (leaf 136350717116456))) (.fork (.fork (leaf 105564659515436) (leaf 105564793733166)) (.fork (leaf 102266661453876) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 105565599039546))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136354743648356))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 5 4 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 0 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 27 1 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 29 4 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,151735020720141,46182978195470,151736094461967,81369497767952,151738241945617,151742536912914,327691245096979,362875617185812,433244361363477,327692318838806,362878838411287,433247582588952,433251877556249,59379265671196,332092513292317,340888606314526,464033908625439,340889143185440,464034445496353,393666775060514,464035519238179,94567933251620,94568470122533,367281180872742,376077273894951,376077810765864,499223113076777,499224186818602,57720213548,62015180845,62015639598,195732667797552,160547220000817,230921334984754,230917037920307,477242008440884,512426380529717,512428528144439,459649820430392,512430675628089,512426378563642,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,239715280654404,178141553659973,239714206650438,169343313154119,204529832726600,239714204815433,486039175204938,521223547293771,450852653797452,486039173369933,21745864783,25503961169,21206896723,32174977212080062009428,208931102888021,208930563919958,490439906529367,472846644777048,490439904563289,543216462696538,490441517404251,486042931925084,490440980271197,490440978436190,481642737930335,34536448719079703908448,525629111111778,543221297156195,512434432610404,525628574109797,508035312357478,543222907768935,525628572143720,543220758188137,244120844341354,239722258862187,244120305373292,521231601340525,525629647851630,525629646016623,516831405510768,31947657329,33021399154,31410196595,31409672308,31408623733,33021464694,31947067511,31946543224,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,66309427336,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,266113222611091,274909317206164,274909316681877,274909315633302,257312835670167,257312834621592,257308539654297,556419732115610,547622564827291,547622564303004,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113760596134,279307900653735,279307900129448,560817778692265,547623101239467,547623100190892,560817239724205,543220758712494,543216463745199,279309511921840,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,552013630640320,4107749085576597698,379611858025047785011482820,3723878398533908715133967536326,33649887875507965694152,295012731564574974149791946,2525699939344351588941450088652,27451673835331179581647,295005647204103767823323346,3367337155829698736959615799507,1851340786573205404646491160354512563736788,33588581533914097254983533853282519,30506011840789485172599468301488344,311907879299243541086212314,23909610725211147210971,2416152797,4026765535,6174249184,10469216481,40538181859,44833149157,3490025703,4026896617,7248122091,11543089389,37853958383,38390829297,41612054771,45907022069,129756600832246,116561923903735,116561923379448,129757137703161,129756063437050,129756062912763,402469848453372,411265941475581,398071264547070,398071264022783,411266478346496,402469311058177,402469310533890,411265403556099,391704363136410020340699396,391706724319651455163306245,33650536567599693697287,394124871286943072905269512,33945864629959086248201,191337842970890,200133935993099,186939257491724,472847183614221,481643276636430,468448598135055,481643813507344,481642737668369,226526510551314,235322603573523,222127925072148,508035851194645,516831944216854,503637265715479,516832481087768,516831405248793,101210296603,2476167837747515523381427867932,110874169629,2476177510334501902959153615134,257527913381994995692802336,2079965361398734984301899256098,111947714851,110337102116,111947911461,102821105958,110876397863,3733767402735228284338795843880,20203726429766389912307142815322414,295012141304800008190693679,29856974723800339790458176694391088,25475964284228668315065503156441395,473913975381508598435877172,2476177510334555939557612818741,494455678061052546466844983,2416735834053376898483818205496,302263925118842132289786169,2367220645020199975997378335034,113021456699,116241895740,301056917940763964056211775,20852783344124462227777016631529792,24989077512599129068293972283920705,3793203039553154290014651683138,2416735832577565334771339530565,461828554846805749273661767,295010370147117758516138313,85080409585223917500413821525277937994,278084965896596592349352268,31288614639056880046414,2941442254491758925938220601681,3050355591687630447788254073172,102823137622,102286266712,113023684953,102284235098,2436495720376259463441191375195,297423793991242605182685532,28042366043830084112734,229723062631056051436032351,478750269027835068952154464,484784271504135513069195618,102285480292,3819501137640591718,112486027623,3773396000105323967912179667304,308304126367774272855937386,113022505323,27747218134252147839341,3783299521305122794240196153710,308303240906006947791933809,470287788290532664729211251,3367337156862788469287586763125,470277161668759962972721526,67797605706495997883648211980384342394,301055294375075096216506749,302266286590364541470970239,24015571433298488652639064568369537,3119763660248158960297195803010,302266581756288517379789187,105505788292,102823268741,461828407236833154376339847,3763492480381354750471275680138,10304702164991478401066422056653197,111948763534,301056475002715806500065681,25475914766627096899847914416869778,3050424501049752422387882791315,102286004629,37192671763905632932247,111950074264,102284038553,3773381483992414502928971338138,284130628156466261864092059,82956292508,3525797111177821447951515521437,37634727005355653271966,301050276302176920407773599,114095002016,3763492480676610742045981413793,284125610047548079492993443,3723878399419406515654096589220,1881880445346907620353327534501,2079960525695456527984223687078,302259054529800367040696745,34536232493505190302123,3050428136091370625695795515820,2466237713242430244858865783213,2436495720376259463441191571886,2466273982050450724810612576687,36749283289814641971634,302259202175839138057359796,308303240906033336071000501,37634654943360616010167,114094805432,101209903545,3763492480381408740881655828922,302266581756288516842918331,555407955806749507813094831208873450475966,308312391481982579375968704,301058836456188620449812930,24989077542822864908519858592584131,70456386216624323759461067773664432583,111946928584,372358007887384040822149578,115170382283,461828554846790351815905741,3367340786149004507199608328654,3050356800613450062417428124111,30992789678531565930422283925426641,30992789678531565876414272769593810,30830530399284500837729454481379795,1938453072505124126963317885601132298506709,479948568225676996370371031,70452816175774495827795735522111001050,479958604479581744309408220,70457359891139638563532955323616924127,115168023008,116242682338,3773381483992360453135567294947,1938453072505124126963317885607733932200420,28558900509164714169720504127623655,308312981777792938081489384,461828407164757958756635117,302259497341767518455140846,30506011848043778176258149627236847,22716853402797709424417319644860913,22717170333583424789525594194350578,3783299521304960605267365433844,2416735828444972180940004954613,295005647204108173386584566,114097164791,4209150892753042071183292895736,31073919316944844212372974356173306,115168154107,3119720129029576518541408604669,37635771961429442105855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 81093067181835985796852452131995772269276874913226223374187288023911668935533080529090298521988903842511342434506060436944777475538976182855050135594192731450151062640737067623039243246545318471784968490357355423023440784524988859403560966170774058321226653958620290675411802963557068436872052825817301168134011980836672676500736978751358380042156717396610455842020326941845328586995276275846561495554985225783987828545091735921484548802290478615886385885748682622696085887420412702493975202587084359382396924146540383244097951554257012882824097544457805854808919956826338213193513996213113539051664072020751257810170245399582580886180102200930392398359395163380429289949419976384830169703015876583716053244877616505813502682648211066777961049447525283890876605096561937049557195945510812399262230990847858273906976414016941606478431474870642248492858463705706024917461768419731069749968618083563063085758100048931040101626993226308596186449764269244506535881767322157216781885677314616099580458678556289185765417370336683447330271885718887757726507569650793175706914281953933670054027353913254158516750636599696496215024471057299255622465137810924481307892796562370025136581922987138355945972087587235649703130266586274392624078154736186268420782814310402039535801960917630102598897987964672690469276223502481826938900615359498529101154070339163912514490292385270261117822267345642911001584996944367181186345840066176604703206829268906011122210156179363051724096646442906672235940834324546042177910311016717121833035597614582502075756498951364277128890491080386168111392665576710236107969047005616023195649160302764895240123669865499064930115974505225113858215998318642027649395290662741984401835075040890138284886570562318862230855294996062246440500759445684278394923181239713048182514803663403086551548487270676289141062112740807363501680940774881441158053612815467959042720103262792191185930278846713918892354029724411724111637161435638620814459498010547834937106449445375188749161343284701357090127283574308711012574413088326044714725999042016898385346817522041619905938115962658574363037762573090107307447069022639297464802046029110113896324731337307082482563440083940692115744338074182244324227023116944528179380844232716894308088235467150455501726666458958903250401134701972028584698445225013002156739576966400713997496023967874887640574261741091889151528860495561181571882473311486300706712658100808625972276659482520171380554917574463568841642869480885346809806526723316396038818438090098148576909508053827282971828109298436447072877747582272241521182257816635520135646002900360209009576354531000306334393677832779777386934816994282484144262357812691611580548609377604350015624389346516523245060444229064863719285746542162497868865850553844462100922089394529381588554537699134175237580737993862297977335656924989605810478396440525211448199895929154645628444369551880626803935721817263263050025580224905025815411172592072319671074171294074721955928801651493139592395637078024650006131035931424677680099154478642327481174019008672611036506912487176514236127873479268647803164933841225306905890292089705589457990603096301767698554893919488681255664765011588080056605194656465053001308470818904277515985022333639948842296785954642225062384824461775439909076815687815847663085007449933206060637371369619265463278673309745658978844545826607230487077020137108359230528751979411456971481187240155909748413933055807984681072262713989701051031980447135964516326221457020422452786269543101773079586248568626034800202881122941974368023917222388601446195983534189423026321317294425525886874966854375633608171488857271637228432898757475963113774449868425093572462963921915954839968347532225013373689933565589087024620311969639049627967789923521524022171942222994645618243661311124188293740053564886491916618715032666643179501695376872494988870860874638298889762550673829251669517695049442646097615857189420870562092904355433816039772446124058934470427752463168059228668482239775984572711706192066408488915051570633721135830379385295019716367703023660799162032143014819003552847278939954063634249982691432243090298626188855979444839946576167448300543802868299543327850785017921409488502957419661192774337201577544847168972894434731294225297884291495100282548515938465621760982133476214057832762943935152330634565368567309484823198861444682476678011800993486764927041950145425724605927891418643486875741721401394987010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2545513032866859723422497837576,27585315141253940271372237661835787,3723878398533908723922275439118,3723878398533908688737902826001,116242878994,1862074615562820714623477649940,22717170333583424735482398665904661,84566512152,28558900509164714133691705498047002,102283252251,3773352469772257303688145932828,2436495720376259463445486866973,115169989150,3773381488715303467134850044448,379621450313938518376616484,696981374102783336583550534367036677165605,23041728506161468258095874416710184,85080734083956028483959120700346536491,3367345621852282965716307153452,2337458098053444064108645585454,28883270503974387380156560709915184,3763492480381408725488492253747,3763492480381300654490599133748,113021063734,3763492480381408776077034000951,36749337333016075899450,33650104151658132509245,2476177510334501825987165655614,305885979580639835958940223,305885979562621034839183936,114094019137,5040561937773190946750551359486418249981301314,305894981663805400258056771,113020539460,295005647186089369313841733,302259497341767517918794310,2476107384224474260752938897991,305885979634683029876970057,2416716485041508486718147039819,249922448552422044946299815446302036559,37339633152170875228753,24015403004543193405155310282773081,3723878399419406482655862362714,2466199027616526871086307971678,295005647150053944082469472,116241764961,30506011840787714231125196656087650,85080896313544063617944993504364597860,305895129976429694563029606,34831632655246777520744,3050424501049698372594478256746,111949288043,2466271563903663596975080739436,276877368242553078756577904,189424401348636873194902144500269453949,691534197289090745499707799550777822417539,696981372074324490308988527741520248083081,489630011036498777707057803,3723878399124258614864468775566,361484464525216039005655697,70456386216624325530816945786311742098,32470161148251430589076,454574999821002989960434326,379620269776376397172642455,3783299521304906568672933286552,696981374102783361978372380764608531010202,116241961627,114096771741,2436495720376259463439580762782,19959772940113096557003625862894240,23909826915584906826402,297423793991242611088888483,28337117550869238256293,302267467254038449236808359,33649779844097590301353,36601258895891119215275,20284846164662158320711406885868206,23909718829193849737904,23041728536384761322409794609124029,3793203041324257920268679123646,23909772878986988360383,32321614270791040504513,696981373615698460698393135481845781009091,285338963446067922303619781,37191554706249824998087,3793203037191682791817545257674,3773395996563116707419159270091,470287197922664710911759053,459410703171527897864082127,3723878398533872701722326569680,22717170333583424789525594193957585,11330139853836081800205657275473748811833152213,232141208409159846461412054,2466254643221995685269370573527,2515784337298990773607721865945,2515784337298918632445968388826,2377133843235266664079709704923,278084522940520851268702940,2377115705658155273135950140125,2218658173032152683010557219550,2466258271770738362762127217375,2515764992124405432545580159712,2278072040624667082946726859489,2466254643222374073399976661731,3763492480381408751883483222757,188758245818256041771140290495912907495,32174472690159777059560,32173968282603196322537,27451601799733551108842,34535655966782998516459,33945143970446965805804,34535655962384952005357,31583672463447323906798,30107896891158669955823,31436639013189729227504,360275537912893099765469937,340930363831959589640278770,336094070185633119124132595,319167042423459685991584500,423142632894712303955415797,308303831273901293110203128,253902021312832249476518649,324003336069786156507730682,297422908529495076428681979,297423793973223807016080125,3723878398533908730530352501503,2476177509596668168808595821312,30911660032861337989466484223644417,35049271596843900279592537636475650,615297653276973453119082750339033361289990,696981374102595161235098419262847787504391,493256788495342665231176456,4090253029095270880087980479243,4090301392622498481251604566797,4209143638755366494641562391311,115168219920,113023030033,4169524719433412293938318611219,104430539540,105504936725,475112864947218479671546647,475123491568991181428036377,106578023194,106579530523,484794307758040261008233245,108725179166,489619974782594029768020768,489630601404366731524510498,109799379747,109798789924,109798986533,282920816586847326348251942,282920816586847324200768295,282920816586847320442671912,282920816586847328495735593,282920816586847322590155562,282920816586847323127026475,282920816586847330643219244,282920816586847320979542829,34536232493511633539887,30255578934535570723632,34682797512225863111473,4863988760683451188,4863953572553265975,454574852247070182097589049,424348016777308802272924476,24795342688717003559746,166173459780896683451945461498086232899,285340734711818994744169284,2476148492572930182314990342981,18986603558747199810627761856320326,2416735833167861145145346495303,91354736381896747768182635488310853066138060854091,2525695107773648276458404778828,2416739461273719756116578145101,162184964378319168934655794120283394897,2317670402747001198388252250962,308312981777792936201655123,30831778316589461103425851427263318,2525699944067294602927847084887,302267467019816075650634585,696973397598874853089400212353379520746330,3723878398533872701730917552987,279812878904908069674180437794372588382,85080896313483610685307660605618066272,2060145022143431263619228373857,156867889997223168684656616128699700067,2476164203885642158507327034212,308312391481982578569745253,2773168248785530329362929947494,2436525944407211570107343934312,264782796933714012697236330,295012731564508993519981420,411048357058066173695497070,11107099725437737976175302757412215103877550962,1399409259918295420372155219907279434945396,1399406601462274136352246328366729336623990,373576969906822835255120759,277153449070441320806481346283101098876,91546620797,5709649634589860699391478786239914146945471362,3060342538067312729345789694851,3367337156862788462685952021380,2047364697973484414159784232609026472022918,10304612958346393861710747389563785,84415389364680805606876328701983331211,279811905220486822755186768686405522317,696978715322273223973710376501422668944271,102285611920,3723878398533656513547049145233,277153449228916991009379161167478526867,31583672470044662272919,4209234309077209236579546174361,10304702164988673919436088834691995,2416745504574418062178744144796,29856974723800044570495395517993885,4159633292952730481638818845598,279289906678997778231399328,2218658173474874540779586458529,392916535835196397548016546,1901697160333869913147228951464,163513705180270131314024230653755331497,549962108708018707482251286044621739856810,297423793973217209137468331,2831207078435629273957365194288829333488541094037697088945022076579451357284733878,32173968282603196486583,5174273840196140618334971227265175119138001848,3060299007143878265346250642362,61149356139072222536005628373580256187,36306615475246240863165,27585225980556892053241344731943870,1257893376615039338133994116031,305890702469599640033039296,95841588161,3060328028448395935792596390850,3723985993964926174641591161795,3109858921414632362678089487300,2047343430893508856518516177117276456227781,19148892559436573398894741836927942,3050424501049698372588841571272,22717170333585195676965467746669513,357857391305911442713318347,4040787420632753455921579234253,1125473186273193690495435806302118689965776031868654545,3733781917667456045622029194194,696982703330828670540887690939094566998996,287759176754980183470412758,2069121502376488532258625379062502541661145,2218658173031756291474678879196,45677323562231731524274072920384882694458347557853,28337495925805704811487,291386101481450518387626977,256320609110236663533704162,32911838036754411623395,25475914766627096899847911732515812,2337507670653596706381431477222,696981374102783328122250460749541778822126,295010370201160965587342319,1328615238961551985241418645183443440243696,286549217611371284277498866,1388516896887678726222996641882120607732726,299849025210844260129281015,85080734133499023252970383310096471037,144902403888464179111295630985744356350,17688162846153458324402461258814463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 76414341474534889275982175951894210863100239065531767677655691343659717118710687489014874216290454272470282179835804228497992415018519332903416506099253323801920184941661299870615150623477543654115021396610344545372471989796938299536164238360600532402379702032624878798272851732128902889594195775752001384900971368427706979699919550225809890378391565868668106409386193496138989436121372900397022114957203500991045044373212704715930021116909371641465096432771136061108758909165506500127427751339229964539858397859882903436057981577643559462673529188001134753790151267262071840525424019899772101028398020129210065730016765696761636093696471171055482737578817009850251574798842030137005881685036428038284488144796297105000025528006226123484453622748355950222231285035052239535049518275565806916047727283601034460899421533878635566883741975614871933204157388808459845451230953595578968842874905941114217986001845536079556418079248820538757100020684922205838096656639136775826341362310241226730093020072332394139471454308318667566210884133415329708951853141926654133992392099586398184850015628206404375320346386748829010176975620367635080768119220965723455018698091459471272987476331223282109172958019843775985443042658559847097229839991758273544582233555261873232355519654452489229550381659343754379983792747859992168934339758324925680606282698185521547290043866401005772768937892543997747851254436646057409071948595860405656546355803910460364654366668304115074669935315300259080511079186429678543010679681931777167479128752960150985215473844704191137663888779150726515666132424269662312851657097186867267167069710692125176556636028830294154267352605246646766252132085174453364855350208686759954441626167121902258464190716153019681123331642622764043214391291733839795706467638786884846641086362298329508811841215611294584050164838307845412172293266881382414077091004404849742774814661263873552523440312233552197466970111638685391975649973437887019928535848821540335547841109772303726634368130785431755179358407906843914750511011303999556953920127499204874746461753252752644035196711664151000480974931085440801180207256887431504117786735210645115091701972063166938303004762227553673336479390498086381949482054643611973323228770585332232081356898036189481577549958655751051338168368746107594053333151578793858547047991613952554196509949750404993167631207896810752946673094299030325945814519113178069715503504037406002736632367483856847747177759311070780013743101441722601049713102967883287382685428658988802221744059671014345550308288183511131020191202793487985895419473224896240758640204465951513810770566966818645490552346077036847528759064675617488674689334458070205820714416229236462539906553317200661203833447108423379409346287886985786906739795859528172291170527526661947062941252999404652513237658345634083686635215286509736024472774896768843211298762874380900675943754945739856791296623124570963447444835097461153140241455282706423265018471978341762874359330178967448773643616436096816775533136063520250057055549157552044062122521253957955041814214861204457352721356226885454876982061442374010124338913742063732015438255826893523511871695130790634014139053257815319574122977925592072703969981754184643727065301790308218707559534312775216305647039433562730811862505249742679757914140345100010779152440760069247443890241032090258574781994677752826013934140253878337874847435890370601593312532822475122293437654021354595674262127345454402455811880657386226182528885095914581603547098345744902235445066706249071264197728342998528219418124790933905305988667056317383585058374274783396120840011796570687713354515377987106909565999494163720689212166485749218646808816705581528969531698972014446844735759749299465692357803414036135044311258537649451882427211556581571021275638572473203674879856413294782850203554455991419943057375663640566962965240761004385438873125707178822374672495098771177529688590304712986746016732289868935171580455909151898993014)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15578742729772703643040896451089409,20446570584895805610716864543855618,1361285005047542413680355517571448445080584,2476106174708214709577570915337,696978714185903634628921937929201616294922,298634195694498312483771404,3377240671421038765167847543821,286547741313379242513241107,295010370201167567220511769,19554590224376052361844830953804828,286549217611371255017378845,3109856503562993133419739550750,28042438110221288936480,214004663324583528757728291,1361289658887129440048280389664088835232809,1285060426603059688532029074533869735121966,19230042004891513066336222298772527,3060342538067312797528396534833,259947093583189105867265075,1328615239529489181629569740785372501120052,2436561009897618968197820126262,3836152894397205858900489783390719197829010487,30992789678531565876414268742538296,278084522796278103469462586,3050424501049752422387882267707,29856964820279730287453196325000257,301058541308287839143498819,34093618750726335108166,4143813095423579207,461828407020607583086941256,2218658173032098639815028773961,24989077562165678022353925388407882,37634727000958949561420,3423140386208715854,10142403264407387126731452154418256,32617194547928806298705,305892768649057679571948630,3763488853161210035830299432024,257529537037775644066321498,17525824341162468728607610947966052,261155133526676654541411430,304676020545159103629890664,20365421138231644363140675460994154,30831778246471320627713809648096368,36602447894566155883637,232136189759849295519192182,232139437269527187453940855,295009779797257610433041529,10527215014066920793887280893230545737602831486,83086161844304760256977487909752542339,696981374102783336583550101968689448752265,422248705954956,1901671769201714720458137408654,305885979526585640750290063,10304682343441378528099473394308244,2416735833167915194939288622229,1355848464654430051048671629087049395475606,3050387024349290319090063021209,3050387024349290319090063152283,3367345621852282959114673984668,36306507388855183971486,2416724952687964710671736804511,479958309151519384916858016,297423794045288006176937121,391706724553847431879595171,29856974723799453842295492119532722,238184952586128548187149491,305893211515041631793321141,31584627239762734585014,34979170576848733148343,307100218206544116047680697,20852822964247396924877779189241020,302267762492004611255801022,5040545601560716992998840440027482803316921536,256318840042486368486102209,168166165811068937106014893298071639241,295005647204103770776638666,295010370201167567222084811,36749301299813494133965,257528356446190115056555215,33797732162838648165588,3723878398533872664338930373846,67797524626382444011397843746247808216,3367337155682124784364033807578,232140323704228161607472348,24015373314535170207209913720804574,27585225986602111447124855753577696,27585225986601521151314490605311201,4549842084271745955562990895324377148685489378,478752777568851908727477476,3723878398533602450560311923941,281709381649664939238495463,33832128924828120125821589575046377,33060384707474399073518,90989450219101622767268362187481719517346709640434,1260165177169609706096111527340017896493736958324053236,22717259512422034579756152682845430,4090301392622498481252409873660,34156845574283226997105035301393666,25475914801685945668672159140975875,3783299521305122776650427077897,76513318154,249922448552426884191353136115234936078,34156845574283226654767691946824976,24015403061363887644775386541298964,33797822254624552359190,276871759909884328860095767,2931567749578026543114636858649,20284826335851861729320266833138972,307095494705136548119057697,3882326258719940343936451810595,305893211316826068484101413,168167626293139807307389284594804069670,5709682301696517132684382637595283649372755244,232141061844209301687637296,304682366567314857698268466,290177470341320526220236083,33945143977044304172340,304685908918776304995669303,307104351286161486278300988,680645826161727554313344410589044968658237,232138551969926839619196222,232140766624200333775738175,3927605124642084160,35126834603619243169089,31436639006588096058692,37634745028553745962309,308308554216915279507199302,276876482798848542256010567,459410703171527889005483339,499298908349725261288805709,454574999820965605759784270,3525789856442185959491767670095,2436495720228649453464509322576,2268179400643084937144448980305,3050430545678850488933465331026,4209143639198070324804252407123,1257893376615922043660958733656,3050430545678742395942117086553,3367348035571725408464978875739,4129922732009214690340228732252,165508034338067274143738734399155344733,3723878398533908750318340183390,3763488853161210071018967536991,8600633083084024112648552952436064,23122858178429835316226752189699425,10304612958345950833597208045688162,23041778053986333224013949181924707,1355839158841326767592127601925615356220772,33831970449157917228006705197618533,10385792185696870026159227760055654,23041778062452503310179474363815271,10385792185695836269885367168308585,19960169089388443691848181800867178,84415795567515960144007297550290392427,170826325554774173964777024070156424556,170826001006506327374966314484598216045,85080896402689045958097187395152942446,85080734143368688774363780433075672431,85080734083947566003203784101304636784,169496691514600756586147933799960253809,85080734004719403193737504735049454962,85080734083962073113039159651401110899,11463938880508502269021346771111344082624976244,77102688553871819059429653044181702009,696978714186309728532488657483610155029882,500954137036049498684588010755249750545787,1248182324174529051580930222212465619796093981994128764,1017711554404873293105251045721857102048736365873599869,60664682252001687756168255950697324383790985523155014730847623,345606332816849276606123645024499533063876019170002893286323265098115165918600,305890702577699229794440585,305892915610443749014705546,37339633152170874705293,12489930944306560906876874857156535253035390350,696981374102595161235098419262841076454808,226095842306254599969641881,10884048715314325628384766451984207245547148701,2268132247813176961412035646878,305886274782577213576648096,2505822781313395774426030544289,1677068371670753600593998911891938563757480,2416744296976998177242364417449,2337514925536680037839022495147,1383067065512425200060090617695749386802605,281713808976379604833342895,155537363669710327169212075616898127281,279289906552890390252819890,84415795537755828520043395090938598836,3773395998924552176819246732725,305895277099960736231200183,2505874764828293120124231488953,430393531643407235837728187,305894244640800547561444797,19797890041790804217986280237176256,232136190786685404796589505,296213834703536110908839363,372367009952535204732900805,1065605694123323202886403400936096342299163153603368393,1328615239042711351141929650579851876242892,2525695107773648283055474546125,1238086333625308026694462641624,3783299521305050719057461843418,37340209683300512241116,10705577402895227150823230565369481900758930909,299849025319003227543573982,1306833179064279535551787825961109169378785,30911541116865416832086569659438562,23041778062448813961316353404704227,478745840980458690870121956,696981374102545613409348063619647491839462,10304424795087642664599623622661612,11285538355462435387017426850203322934789936624,1377629194755561517697662125271882166965747,305885389230764286928852469,165508034357877941549763662685065450998,232135010051022073519674871,85080409416844729344488270072202434042,37272306354354142867972021413906551431710042625532,631635859755516942799583328910709858899453,37634727007558166058494,9244743501107886287295524361774664081632241755830385939967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1798737213844005643997453746327808860221888435157214551513106777111293423460545794480983131379643419975780570219272543857033895182653270377928746261722875229357363490324380559179064467839177980393454018385042398788291644950980228928776998470834743761651220727254391306567059604421037624540917121171585954191564726967638993458171804882150800157425962281492929406224648330233638534027007480378991223756203096199876638171648576677596108516556498013177667003762542401179306386993682964732038742920401299608932961629198672122671997034919711265646798800210268106981221362533429662358968658540634407755581161979483000597384753446037727938844553718031985827116634301286687375432094592896716517632538642301337009216728721386523421884890853066362867461734547889586119979950373950344179536447021210769223076930276980310375901933997421878376197790786809514050617333847251266329751425472051403442170479208224276997632808579884523701972922551978601489378379095163821358558274083515586796049147525789151929170761001164025496335434248069982007937260225199029513772934119518963539981715787142152331766121026461966227012735595815086507318502649851848933723654418474944940634632834044274586042733543058311562416421996359557576389421675158550961958404277060502039308729278011124601660895170871261514502974395440517801275230259711477690106068166811043814360214004879603788268491840763513684950127330796483787421055559514725859866858044621848029284877983432296890332173532996692915989933668766954058922065526363141695865178045051563453750103352251193069251375186572548548699494310287993707066330715907633750071927221145469908681644580487454935991217499924277329648067219425813292592582143266079563730667290691603737088052112507978426989994293932915483822877841571804309522691521460155682727375335745568371451068903090792280569501695431823065722124970302660592475759719995977010346121792942100463204083015780408740720224817187668754242057449190623675986991899367199366355738193813655281081879689150557642155047701412529711555395099214453303510812296629979639482289231152865269502686899345568342082054642907931462554803107348302357007020114602507867968278677739898718699729865597715439243871571764733931538287199224509453868163610436331046704681649042341544079423927039178935752295877320978386023487235610547147229379822108416328296857635694099594551694402827459584085066331602872805361944625337868217080769992297770379784337562705973629995831417026404283747165151917626162075802990596191357728009201712114753306173326519933549680095345354308992743738227517749770077617345590387199879384890348291324896460206676129047728076855021509578813867446297581023801582910512142924987517191611462754101097274214812365211623220596644307385205147546376272914228687243107314076815818706251875016611614106921127348154843638361431959144161037075037954849245196220860917706270930553088038629541781381306015150408889654280567792275950560362110029055197828531261628715194984490031716988076803317146295766786125306725668359743566381560264780643732725973792600096841325577783355832089513959536171212269932824818414949541157931442222840705813502885969450005640023525753448088513249280137275707267585987565271073216684965909050042136299571247432870252867089323766115857950388213832391204514134604231201973633769030656391622126245270947199162481554496624371027675508387208342292016474780666224962151455970729176061341441983152357989040375713946802377925108933538606827098790077037274273788566161612530606946554531280644081626583832167671408291582725794035298895940926759152835760715677556785305920705447533496969715069312606530573050203020806041947127520054466527584456302375910687155625750714211199713006585705857551149996208802552847068970082820351642877534310548933066922476318549873782171726322011836793834756321422877734066562877761369702388758025863312)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1128508728162583775304629438693196298901246081485018625,2505877187107439153046144161284,299841940706251253621757446,275663424097700137112966664,24502408684908899884795727566804489,696978713942881184696612296037158119314954,20203696714369596246749858442810893,308312981777786339131889166,17663899846303076964073697593491385225784399379,37549733305516216919355087254947757763032488670834185838087652401700083232,423142632894712304760722977,165508845664166816709109368794273289763,85080896283817784868445319669868369445,3050424501049698372592063321639,1377590642356609198613608958826543113573933,276871759909884336914470446,301050276284162521898817071,1388511583788808407550309123528258266076722,85080734143383198392956350007671035443,85080733895780679736624040544194827829,2476107384224474260752938997302,296214573077765996479419960,11374741344232656110176523140591679838802155065,83086161844296297776240185505529599549,380830377106427428381627966,30830500685095895032000235791357503,3763488853161210035821708482112,24015492190628864643013307981305410,13782557515394525595008647436300016585733576264,3050406366572054293003138373194,2525699946428766116524559078988,2347411190672353560825658611277,305885979634683029877069390,470665128842147467173206928412495342335715633137304299936947344995,8563954436618376301135137823358614712854124165,1875108166291528901280200920420511260942632949514470761709096235078370172657899188,28558900518836120726630940724336437,315970623843532041528208987087872988619456382332817061555103536950,3464771155711717903053870960810167302315853659470195430410166503118706,419653884816244057580173625609573446636970905612552433449364887418,230707494390106019092016915899036764598197848865050659590420763029939086596000,51629088884306447268777596342430629131388525767104919403141113,461828554846766162560096251,6106198640187747260836853040536704856776201045323483715580,4961127154845808515810283739743094906626216283518383085022139629377535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2484110388618142826450641045002758353180010914666942000495698013232304603187162093936947883456959555364516773807116457634630893064932238655158126929299853076190706482147945414714472192643120010925402048478528741715888902724162139242906135704985231512149273841487829000440554734134862545025989188652348451265385146065367597911701194856343743192852883340200368722280928572092002024230227390090995484531930838666442240730966342761186764466541951416104630921913504392029355975876162136034052448315216178242855736330669053536612392248511767883854720081611482186760847120683712528175221364555910516060607751614200356724597759183291881770211561702551172896662945088613468658679751529705558674461867415851128768660496699846834839845413036907302098917184474372314181659678608645173738196193844828034086412786494210081209159241464744208299283214660346731068836973895741341790123801814041032579202781947536580799917745524337916013271773539751909251543959055539591781901083688959756109987918630892733660172141899232115857594131484284216143491997115521828603092434022248709997966757801254072506007694454904743830102121271534641223980723718230919711276232789544807012738558846977317433331031214349035422829126149120475425421285254000811150827087612704612499953952140020969757868350427668448423149431414986563391547778273575361185305962038403700141001119119457567060062760272069253951164062033037212260326475154575021566060131518598158638113125959416090182066741206701880822964823632331141192755821593542286630272780987687397746699347055052839591651789302337225128876080760084060254407217839682502222428642057510164186466989874975295175296453993315607605337715919932260814076551021867868764534250621622068855816653797368222640970237785864970287518315542785854450635402748225141760551416772338352807855684601110816526204052900015670328762159436854363788684963790868977460124719311000304815206094137080234566551656143691621527468185370278138374468409870377711059932364230208808063027351059181214162652160757891948410240766549597069168386639887580851478050567065434440405016977363268677585066889878331238763694818050756383364361664107304488029047318024102910748862186600211771634902364487747630051528191759770494132111411764192346707471705603027566471776596596607926137478755398274611803186841258592665615312492778957426100715552007150538715734888255655364403571930792115007402016779372399102636786137078133218550036644505827210710553467779656088353897882490560118298152474413486850648732791852524993365399126857296604030463302449556780045319092641199297684117849747120644484026269239456498153430284907479420290851538411033631203197702101073618990285073959411348489137320898461870997455290271475887993111850959033469760901009322931786987152491748675526945457393813138428457875047130977417036324533014894423093374763795697655772177229322190328268114278334437793736867951013489638347775530398549787887942930427184940296)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2727408515367074391441961919912691969535558995687393735918857593688741596304185346,3367314186239072009213235206147,302259202175839142352951303,6302292200999905456695941575713597190097142109621881575432,2476177510334664025948669712393,1377607923699847395715645959524531767875596,3050406367162404153156858845197,301050571432061099081242638,3783414369405650210798141937679,301049538324314381729175568,85080409377227021309897257387905947670,29856974723800339592247008747100184,3050406367162458202950262364186,29856974723799454220641849069541404,2786753772340296222539384925426507161812983217192749595276687257528728720387545127,85080409446566170472139975737039689769,3723878398533872686337485445163,422945898585995047801898150821829101281144814694189299849516161076,3644650234838854613822638233654,1101584942323214181522807468286983732678180488249940023,1045417885457652033969117699810419135354938,1328619227943643260345179929275338797881405,3109815400085126236027799640129,10304424822893084197823454422931525,3050387024349236269293706844231,4558194811560859723,285341177433676756256200780,2060143812922463743810700843115,165508034338052766886329406259382458477,29856974723799454220597860818655343,1101584942323214181523537684550316764228653585261009009,3525789855851890215112350799988,34683914569881133914229,33183923690242615170442493933328504,468279051928487418082532183566573312809084,73926408317960270801335313725034082077635126551810031128746110,3783299521305122741461758974080,855683114390986794615443271240517412109341826645405991126691769076008856736961232050802489750123257731215,2075167939746335136593578799770725091425176866877829124300589124060338786666748055,46407985052677189440109368644058580295515747063960,574732235899089189156163456149957581737006199138883759,2317700629729882789383268997296,577186692228215919111871620164113714583729,11285511104951098538181693921800250080659151029,28383391806224696772299602976312223190986464561464705583733024964234615062,27610342302073239584991072948698451905642634978705580876147756328782829862,20528116211062001366361691396249896,3050356800613450073412544403753,2436534410725430145571917633834,28383391806224696772299602976312223190986464561464705583733031561304381740,506867032645795932000905142901797395778444770968935736531655498033,1053714924652580042084010682390563095941817307922831672,17355315440030241348416629869961505288561761142321905155377701136651490225628155864100207633582352632954047180271784841425929568663050595,1904777180140720030708610432555473736079628338858143963193520936565752031632857472,506867032523172343122808087400506554090244246600584968453504670101,27585226001109221282500412292340118,11285538365432213460962949603711718678943766944,730417606462325292836198216742337471313441374088108459,127620736052490093754503154284341664177,8600633083084024112648552952601010,20643184194658586357002675429686087659278745891705205505462786009020148794529553783220,1556464594884470013053719346923721971069514025538120119494822461983360326554644559988548377017,566719951477968629607645144140770120042566162289710959150730903197443293605705278877179052863991268448746,640298124481493763263945291558646771240627118090345183738048178457758554974092118864880067183439851159124971282281350232433585595468236370762713902537185791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3639534278819140952512690203930287821631607911157993398864921980266034646212727235449812002174862592364878036260562360495747643582689897949997610167451927030820919041031837783761512425980570705471710394204603502389268195425069633407254109126995547250739556784787220783731896500223219469099584297569430789890918523247658158876471669702897008487930177314843287066254184789584889928128698326085338535044704628650421749082274521473767582591891878988595663484680984367811152167359716484138105910890580801376705359271450845991271474841626006840928522529805109908009588314663486374050578062543790628388554657626563456154731380299537128588752621274311194414089198888221741237721267318346352180947868254997607170496296307820214379289882971824927390069153674590312992349414273657630878524998254209147936918732985677743422192887643414004553192657214744910682711443835926882301530474853791999082266440615937694706322961873384147817842894194750897413263598789511311920011034874357791091297139084032871166776520616432033696181144373410158063778619203789337355106485769886257424795258490908036238601944450463094709051711097425745788481485199976157876225984109155319954779529668734448017920345563031883455708162870760493455332158121632128212133290172408518301184283586850466232880310033260755430666396005406693498730693745108073432946369936105033904830046528784734737610467933640581576494542717172776102399001961570662057870155596172914462625189975367481673209462152931113648338519846774914501649865997295026894734405615698768336756830434580412897092786326981828239338950857128158125132747274981785823557872508125734351387009836892663403880385800035083269260250816500304364423026782070649771451776310867970271936289299894990081718809358928303368377434173825171783707886530360415668571418323077325329526296518901922235192911620891771301638340290755562069284950481224489380774035297770684685960219750756725415944667970359222590690908574869374101346078999783755756554896607881795623811723664593304225780495529276402241417543150639253773888619401154220331755960572491040071962401781589449514976549345245860830125869010282077633679477236228607321113974425920032723322576222828692203970907804139394688370051197178584936777563284707155408212472381157817169725640205959041229431897344373397813105277287858026150382675572533926128489248398545426206082854194781668436079434011724117486498513186105063329161311434112016218077401177953829282405752310120172148787100552776983715685115146650790052230969180107443006203527186103644170880761416426002285813472815579179729890750469569007359286454305619396320008783384701769029957187875600553953155441488440931624782025896396227803912570442708269892323871936177833214379918739405301234714673806057773266213276467303275027131206212682949236556214548639573392924082187849763259915521543132543241681199692956917265096975596212994463710395020145538980929584854937877877450392268069908615428964677262947141469456384868382703584394138110941449)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [127827432762024333792555629379843120275406497132603058318533986307454191669023409970256450,506867032743893605548842812924240614169243009065226839928264235592,189998118944287545045965146608355632982447397891803494076535679080418072093998026761476692,22342886082873274187979667155826317279726375244012776927103013190933886755601413741147,27585225980556449277329382641408604,11107099728096194037095165326166810727857265248,748378000440498157717358006097123212168730302132263525,748379827317544817358646083917267392831555660601629292,3486301506421700763510507575917,89162305476372025597370451604129362310503344380535,92816059602352433060995503524052821965271899347579,27499739081372515011059417977280737683723058332785465067176445696386439815,4165627722462692014750075673909707314609116060372614410990942702213781,1399409260323755400824976887669290593950500,232516745676592709530705467240303265091560855552279215417534777781335171701600,228897801122214162420540655898510161678196357783523225387194589552405082184578,2588363881825619776139755794302974046423205096990094387014046329281456,10304583293725074879822016734469041,232516745676592709530852610757469216451476668716057944322743170779863581629404,345588220194535438002697042555188422149096627452610593714410382638013875428341,379282341829345412231555022014703769641250972283378795220934255551233341436774907959351685813042362347021869576526847]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7011621102976383370025126200319559671861501433091788673318289561491512232175556562108568012505925941427768468412519520421207819768227450314998186440820968088362736105276786145320673619592644843912347780718217233905802682316090018528333587016565958057554967130863758540544828246845663154381971249427456243678545696075755551982767275637356441114274113644433356829059785768190058131056711173682123109662690050290629955818806086277104634020865645600679758983981398127127327675275234347879236697001379780342660457734954343206247786288711427440643391034458006125211356733875886744373086926928077509144949394485510668894498339698138226475481965841708444634280479506455743901116778722953908895437903631177722021184257054918562256042812176814064625070471373733668775372232156836276742894433422395960835424939252351687862242286550709737617545479510432505207728655370276956590318188237407281136771212366785272305120855543786756886274845888704054571075791742357553989998220626866417766236639442587595504603558126375037667327596108424472848872820886511743564361792229660190744233862444712057887913154781722567823090997916063171150091389409691434202777582743449542574364041891904987866430752885285068597012598272126255328928129521617045441766648240247258756772684327207498215217676029009081601611119458557202093260038259832569237569712541335298639775708847663946587362474810635061627751104340192209258950377336680990391129425357918620777628696618358649796996386901933650453022241540463908185549746461714451256249570225100085069384076810453660361480207047802223332282708101440720709993277680128381700105062944074611259502736310277754385068856281850898244400558946461785399930727474042569873408878341739794478560666321259406975712871891630863450554075041387549392531524429633772426322806701031446065066638447782078313313425247336059361829685558404283070034488181597670541981411510132761489062388171354238165613641387242358011086453359902124508186216998740265212540660177086693238517499697027594710308661186980635317964427357944883548360520010261622509342536899835547314477204345481548479732767608418824492017450473465418047730548328387918851164538497138732855336714113130566311366234149207473473361690498812729425217133380277861310385893601793010910904329311156792047194070672279677750656868562121075700652000521746528775583498263367795107111244349474656947241719095929225704829346157930332600713658414907696901215769621779135114610024155950852880884907805500324954694986521293488899940656257278906627532651000616449750202297571740633454536512171688359779226006072051284954872826268252933727170880336726554546940941716758085523124351157616512553782346450090100655882365324141524695806215023538867076292586223537211452558954473684689024613091541557142375637024618982166659573392092586673666925945092)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464769507595788180212353878944363182493464912288172068326781515373971,769333375756538615977097946760441595099372437824773526,310730538305150212678589847,51629088932208625156980838652985380225917748714515317727862170,62074088152138375529537666848333559314217132330677282805161390,1845483483960611424726261103296391377930316443171390667659597542037011299044335041,575683578855169401145686394610116185027375430698778435609540796668140967467286826823119334489872816578047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7943021311336714081813497595441532419160528062631182580583886719169332083646572993275399270341328789019515079749295799360197850384768653833886502934651729407116526003359359092100951499173893538362376832992637591133165003876187645571089506107528622858931966694733859146693531967709120212867503732747992485934841785060293783472219457413848953795726548030700170645527738387277704712248652638618714832016877497775668325115738769385881399196524306890095331690845082749266431576483332025528844716204221006794287219829805859036243751896914224819694906092911977687590415733989997797494139665087303773919266340209836961100517727295383344568854651009877951127547755210088789291477366469796520453945613268154836735013564914261582828327932173889603735069882587707516991700919013246425047823169601247657568121975944708082717177088442935071460049048084978532893939655311520295857453218649104036257220256169007165210737981780144087139347265089340404818327678257598759722646321278417403290687823078295153422420702440540899211366443814157838920503810629646740182593169381901235498526341074204946239206985437259446407038704555272959004909557212869342777294606905205666671696186836863717219191670561107629170581145814848426564496856392846257167620552546170401199741569556979369295494925688392379586358142828439142822250258524926214056504683696806651188305890988602457766484995155181486143663456591864128859214111047866200430229696450669669582326742049506540763508672267101920459715142993769529380419835143717135935738613196497395721327780477951236849025088077585198979138612310457367326355955264824999700781221152818830502325133319214200281904906912762043437078400364116470634327298174127306987984239417938863076949766217123673113144279426755431632067526273569760935074191656061080544626301290420454815277472367971765403843545179438761941203364819209979754091977272319253334421674801931138509608039843978663199169625792108749107809789737850478412004084389445043827905284256051022360796173327842925750810234855366452866012946897086665718575907368644932060456421751775701998220465232980886016485137415070849274478700636751799108990976984137080768051362667532538717376089500742663141244833196509574791094867351602247024103863258750016313784764407016141732639541023712852403957093233170119305991472769155819786057348272334426746885920199850630544856582320272826254622733077678125830729268925630444933027574800692698010532240453208087558085473870490617725179098021255101578936170217107183336915404228301547405207265042932738179279168943604506144449848054934648394901532882575124385975843003710213884132875624815693665332239243172969615283062281916621700508146198815039154008015124828615271392017013796135596485572480187869549795624072912987388337849720)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [295010370147117773816503887,422945496532688986842328354363325583800471791050802254429589249937,37339579100177643249554,422945496532688986842328354363325746109280733225060857654276956120,422945496532688986842328354363325583800471788983884199453015318498,25070177490018751505058565048180707,422945496532688986842328354363325583800471788983884206050085085158,416362875603509948759094644346999200462715019611245968755803856875,95493832963046826324551447977515458959280447670551983286084558991743904295570387037790207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1047391232856013844378869682240902939742992644200117772449624017258760253719005688682637127586961546701638662976503203466979508668631978894174987934080672256487714247185509066920962530608820362180417475648776577015574924923977257852896346834725020302335361557650579633884723792172097726113257973417998186511453940354015065180162799083021479205016182251938120310007755975596963515225581370888259493378448835125110233827601605890473327269991355660843568185092016124697684459896704884162927325886282614094734233263929408071335056554932624284446372816324192261219992085652872477905683070844630211079526028573631973281218990758424809290831151410087318930481579506445389334275194160553437754305836006809658261580562675621135710103886143725409989412031455566205258463459122880687592595854607248896987883527763494202566895277387393299288061777115918893996895942254985384361403208187371457014471101176354314115921093769867337586764115465588224911257750918114651945688539536145963318162924108322184794253325820866210224575656254135987274414405518310242888808825504352525664068365766461516920602367126032393477459583642966192746705000946802345413393525264584237480075804387081990890822233984508994839348099684827757236354857866434128562517687516305473160693156546124807060459431008153443660946273506774308437216500606130270017752970373687036234009152996127366185676543112675081868315224544012780144254687740569287210217958526357757477449417348399355964924435802115890216833718489402036541290773734626073770518569598111190545271054100294484908443792495007018965080521309113203336862629271027323413263200856421505158795927093330340481013922626037623723381742032965343988917422901000766555748943303867929287824758182630868043471467042198919037020383247453110200517759198489014056435038494894593444466993832779400030810384236258735385466824087548677665161678048441975460521628212799223654852511705487232505040821524169500130669285156095165709101644042675789752578726257595994673729331631866970072797711014637652185178264127366511823693745122582595472081503439640328779055282145596815651767248359799584588569927529390651760484478337638823890360415496806837926775318258546837703713656048322551541637476313995051125553997325593078067267252880261098509519476177484274438159659757148708440521359971676521473387871607534370924222430794050708111341939413810917215215264594347068543070721077814180976590603121660171258391693789071135107449257019108292904925897913441188755487239182318432334016927379311895537460831922056489780307756502862444356348887042858561425505698451182640269067377693832098433542003838737882635481410745763679361973371983682759887983129909930723480722023287456377045173312089978471837698006532989826343605165712704510934481393494170959799164265283242673565422447360443134759650463656)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4209143639198070324807473799195,9220067906450461886765838620179689699630909472691001106467,4326807392415580442644604932015916781889429700,6302379018583496550772456746686553768828468047945873137861,3109849250008075445639591141574,128627310138254399668458335252754284172585120604359,3525783811222792113366019252424,28883349732136901950712539292803273,22555000228333510446151441266057418,3783299521305104727055732285644,1257864358263297914518566248653,22717170368644487329777069427564758,2436495720228649482054496198871,284124281611710407660216537,11062498208452790201900005015114915295308587230,1045415228786829455761797949068030960083167,3892315606715947087957032313056,3852701525458814919160260337889,3971543769230211425550576263394,4011157850487343594347348238563,3922026173857911161597739409636,3852701531657929866203388453093,4050771931744475763144120213734,3931929687973079256753804288231,70157654437044745314441456207798624113733402829033,33102794100192273748222809993126122,1260188561508044655911585185355918483312165798616965356,1045417887567339584087673761923824240173293,1045417888541014099398050326985730058035438,3922026176366452178438856745199,1045415228705749342203498732358870035996913,8729669328988292655387088162016963122824259387315957407986,1901694739825431200318865023219,232140471368281353145557237,29856974723800339718409384119148791,168167139000268227358391328685714055417,165508845783010271029999256279255359741,8564177683784798918624673400602329491743908125,6302379018583496550772456178729552753620800965776159711523,2505874770141603944893063766310,22717259500327315715018478680940839,156867889700095795934810904444203835688,6106198640188193384631181067729555650618524843640248443178,430406665797251917004546347,299840317266700586930938157,24015492194255641885658020816920878,295005647258153567938289967,70711159400813841413837167457760762784351242177213397479727416,1904777180140773950601342132068465950050102493411956082568968832621787621849211378,97344406566873278882419384333206295144597877925075609728233710289602017718205365378433185997778002431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 30860737407644775734846302653788896964038456815826856203314451941229080629058052703441651014545064021313824821253460205916964594529001146782855808707275166952722751552080552368876906243048492752363740178807646642394537518015348427666450361001427453457065517891607386954779225719345893482352479994329739377204813740678739583215719195928496399940298054468485869633680097824738876793891968588851453999121870556301902483133845945460586734184084636545178484567756967742276163685402628359573589067659313372277075272099193380362321850689954799900032004402728946110756083264944284676034843718749657249193987831316245272260097631551116301434193468178322069270238858458199196282841856349268760646900955637661434571244601892519246630019272594425753194281561295228614081284920305102487421388706070514077789878452494424938847837863777400114119118072899499584750553670763098857555021177631927013195926885522857270282425499373521622403737016070473829310566214460571199058720522397347606099903975645151852182953508996905464493175156371793776935938497984852600396477583108802686247295943915795110197883679180031827622035461605988752146349758016468666050691816956451524837381250903568698895035844262405921014000556327352936445356212248826116043477021186318255099971307206129009686856636150893933539132340286138115985538858867880613064371175695134051326203863803140360928263760770278131409269537908163129501425151582442875828117696082935508942526512872400407804581831679182865861369023563953409508859370719421719707225509383409570218183733853429554954136499568739269267410115881148920466722897997737910146767346679641837130689950624763502552207734621872338444767340603678402946907964310808119575837855783164113921537549880187245199262897006157160416290645516518478047126219178187987875309603791939087515692586817171202397607810185923248379423622776297202227597561621850756863584208473029831075252033966141898715527963202635464752341027212258018479691691126313960649088781860883127698124791477931055910754649094872956235173540695058098077824509274749906150710944658840508121965916624373144144399911170083304168766156193402721582472614403051986599549400574581272298045021887041976105144064411071673903757387399682713555012668954351117705286310528026128669304226641437044648833283415809139398441264306353607151855892636311479689669943664265396144239226410849402906123054503394737041363413223194131114117957456219808547111621455315080867769689020439817645566447464311317705148347360543605185862572494425245783827693839047279674849666557786345099727375694239461821634868712545224006296878193025787296599948107259787830386142315065054396380547399497024027523618259377024326864804011256574663132913046895654561546238485819732045978482355261504249127679391874028441577047970645274580327167988057325372505515357846456456355600531980859892571932639696322317573531039644058351238515321182807539343587247729450211137886413553272021996135011841956552873592719250111318537552856)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70156806839923882990356292790821387282036249731718,168167463518815840860728007309425156750,769333376291930731295465842130072357367417343751135893,1916702915783829464412121803398435084116631,308312980876996044913451672,5174273821584839267129660755574919706605920922,2466273990020326920764349260446,664292329748109851069134687919590429303455,411052931922660649335399072,664292329748109851069134687923989281120929,1822468994720084232015351915171,324002303052118028772844196,162184315222353895374032518914072781477,18012919148377662056769283984925350,307607415238895803786696540796118208073830897204123077579794092416649469829812,513810151120622790387409589,27156904261108635738807,1017742977359174497359061725482584700300035361186456250,37635321559668350362299,10385831793732464285973217432347328,1851221156783989188807646457891859437593283,156867484299498984165461861715700359876,75109576449606548619117637523169551045,8564166801397063637015568182740064318328611528,85080734133488140559410610212701119186,10385831803401509659648809564414680,3763492480381300654490329719513,2337507670653596743769121792730,5709671416650001301324408101162603046240821988,10385831759876343176705040727319271,28558900509164714169729298610037481,29856974723800044570495393638949646,2466208699761007570070867550995,1065608983126449843043044246157962888101693704470962968,90989450219105611668418180277096484963632489177882,85080734054256347578266549797810119456,33102794100193749559848082237039393,29856945013239101721368796059968291,2003710194001987033163353475548103224632100,769327164374579959639127673631001928320858987550384933,17282514680680630446739420717523752,3763488853161210035821440049961,2525698734403443036390077276970,1845485293212005767663837800467890653171929118817740419944066190407395220994597720,1355847134777367428912188948456249638265690,37635645818847963882376,46773628212513748399704158986458145880950144902084,2525695111019770718121760629701,3464772798604902822624438188844613348704851499523688011090992957400013,3763488851832612033385630442448,3464772795389947755475117216652849801576355365320178285328847904613364,3073749895099444848071144219383302174318262871875068493133156122010623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 80265312259962194403991325890894030195102583105643308030517217954346011577342629160682638597899950172224634304678063831669642912821262280774714875313678817391017671966384051365703159390097407951670530242013553613095735686629619863075721357884841456528346496042603400667243757376001041551978729832580615740779148929128523096457975543656227987000709189703359330181212641862051208960242644521224585910200718784439594758779044147822882540097076801195387048649783882964325307514126140220402693922105681096075412302006883884085842300984716802982653911020569946747497930382372153474321496705590985497268093564631771808398440512804432939195485140563302161734938810850068961649444286530085739226125061834584977825163216988674736905439374477603889765514648309208415529890664318373158264559947556353615766328931121694989016717646471916663776329758107139950636281677492122903319943559604438684656294419350414530038677818766409264424333664062544129854013867649682469629695649771997879165477514353274388329778771683843800419835020875835762742033678438678597842075964641672198430879607309206130672651176410638098598955790465492948352502552241537215668357940220420796561270878362005174774529637425040495004701006991465906104394568737339140533453424180986696121825402452590702317096667573912603456165018296807526552567549165894120110229733630476289948581524936983173047869840176268218805033860636827280475836882570162923804706020970503263942875838828986067008095886020041346830458917097013288800861553960172996094175222834296125562889283165862976105274487154398701405857870510969556266367375459614102741294324395789464003024615760929623916939584082255832459681166789249524822448858748214796289068991420454392502776628419744727274943618698995855908962119569007829981627801682760266306924613924619226110356033600841645100278802586400333397203648780272854472125567287232063665367656424223416108337177639420276026236757182917592526546837872042096566100871270939098938458539663500550015637503303139792492858162929606103139989285649714414841501798771871995237813725154411365433971101362932934665044789812641379416349787921811603530116765234382080982756321251154987909064775221005127669495527467486686560601327994620376353898281468894857871110798752338240991070263695715953023998259719495578514379838745924417044968103093067833803505677461023045577210810226420512121247414448655813508030549499351608855148127334660744576777934137937906203029744106357089370200187508414058944164526887089065128405414351231449329074212446789280841735991335379500202858473219674297681636163746995999141365393395319817418539153882550389605297175774454854402842207651723452280994298658943474969611397085866662289696791821272473157478162101694166879137824669279483206099139397075419034698002244967661911572895277868606974030697446104933328523830548336361657643319026525737517563426750387568618643611927905578836861483466767927794910652912710189572622393213889785089443536119124905481220871023519938828144272393060974244222296878506204509079569755627081145)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763492480381408787072150283294,22717170333583424789534391629161503,3931929687973529689284308771873,299841940706286437993849907,299841940490078471507977271,127620817261356670728523753420334048319,51227256293527084149200695041248198865549063878475117059024081,4169533181028651826599611376874,18499667235662476670417514005669100,11329475542227578179902266043930393810800911601,10385831793732464303987615941829874,3525793483219698919139366249716,2588365529138374790832911766993241722131706984802604579853028183713033,36749301304219057399050,338263462160658979650212464729960147588739207503848732,301050276284162521898296609,31436548934595548849443,4107749086650344750,4107678717906167088,2436498138227898598116036322612,301050128710209930880230709,8564145012689565923378682229689880355033720118,297423793973223808626894135,162183666145628870042725544627421127995,276872350007501119050229058,769327164374579959639127673634633428146185744719717700,459410260377588336681723205,17282514685516333725197937416348998,769333375756609400691186921440322252943197410071323976,769333376514938183280772073545429540093900958810940745,769333375979720298516037118148572301550340282667410762,769333376247329240898404595847000920822120620739175755,6302292210865442960214705509558175797113180106403154404685,769333375756680179423506476640722634861543217859306830,37339525052583531095375,27451998048305802028368,34831578539479455081809,461828407164722774384026962,19148862829528684590510480895780179,20528254824074199179693125720122708,285340291827831633759872341,6302343096333325319594334336803917688118146221920486335830,2812717047605735539791866275159,1257864354426267012416873899352,169496042942969776017127668005491189081,3525799527848742913905338262874,1267801728500530172937626363228,1881891329073755308344841184605,10304662521891426120934952484349278,10385831804610435641393031767041375,10385831759876785952599403114964320,10385831787685473950608843332298081,1399406600569848072684700275548125302629730,10385792168770284481455795869623651,20203696703488673520364641367893348,10385831803404314033122381105374565,22798626846204369433636498041349478,85080734143377149040987331453011141991,71786750255154611560057517348058441064,124236203214690940100156617822187967494631274521961,33797804233626825139563,422945496140316239892110757389666224229171660970357375529103828333,1350402613336522241440953136410599131751792,27585344862694772468870785960682866,64474454399206649762949675171860751732,83086648750891897923438366452066592118,62072690165977061014623577504004627247153244938425652343940472,295005499630151183516181882,2545513032424336043826134099327,605616385507079265645241596007574638450954889426512021301208753543,155536227854777356755579282400940664202,3763492480381300689674701809036,1677063049809188957342965222160492345075087,70157119137484900790769870810821612426302574503312,232140322929415510848021905,3464762925778450682821834310681521144136840268055591088738290308654496,310731423748865750737003937,76535132564303588989627356580643620508178250847099109396129186,252571494139769549044367742472006051236,3525783811222792113367361430949,310731423460564987855545767,6302343096333325297809616308147604059883445078080663496106,6302364048420798073633851676173365880516814865529599600044,310730538305150212678526381,3464721783543467243937826256053333417074746227703989881826005278959044,301058835699517911549027781,20203181662395035455996120788739535,1904773561748480678548527584349612513150088841591292570231940863511150810314483199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5121212684222725427257253115795535883898206258500374567204075113356541349515161192569326230615849035161393492413742104414360730146247243283038496617394620983007277340153450498790295274273968510445749872350079905463684502518500073748712112737634090306729407705044996431680256885668045168996671339510265794959555166374757581035917869270754398691712419140805226772203158034510338620262003111227442611614853002617368480024854927687070180823281706244402946814528869115291244172033233570676610781593331239934129467120317284377121600938095751743428829477975067899193956514062765638434161030140969109138330722990833981359031309764857313569038112958482312437759750236841255920149412670975256746533914824422202560063199471010130519714529953035455722950496847083594385396519461983977385635256864865726842218255469125560598568589605593154864791852639200770223762430089353166217192906692712632493871874157405281909039953554976388797886331169880658363591410177014718510087471813348739719335890807341491819049830472386488455298299203382089667360615393498703251264312175533172720220582386451351931929725149369242841647703989472441401553407525310426820729029296209191926805195354003111718532367687734045337744332601929856094941237506639320426599365498132082154568023178994867347228726190770877725168318748491979733074500242366441036533622123352563475678920034810311602863753365634854132451807284877471212743006007864781408439569259356935504793806012420932846439170995490327356658976722108495406954467497110047893647446811887163361253432185477959205265663436056011759378883979256209514263801074909260148530208069618414820714530825805449154558071095876077243151119070881623551101887489507881705216117212918933193673459422305555152637292732562868044664805467131501661723873447487099521640021396101665080854534613533592315500427685947813173172662044621695154273760441081604579510284593634891922742255947725743570377832358822327689138787306970428936647712222150391793515252769893585807497071395914310547206717082123709672938643512576521191289735700501166764551454994009792268952584840530465403438918424969892558965827002642480413341090696708365209043586375703216021754028808870061439756129265538253922593729403545244010524470926752546394779450735498811753333074471687143281786576568370164530806656018052574100358370004448977832909421592835169492660015859399361767192537831341488380445646354380769984442287247459314010820189337848330713906553365172632645294541378861795791225171903035620056581983428845199084001343645642995293805548975964843093494078341630409972570765365753953340754429909762317307262751478268450459054152088081316239859973988296114187335760484102897177385084886129557032327746289002058415413488289007087726812525042413816654933521455613913991694634633025829099933085778267808977405109224972266617465731250622161038089187348606240078158589370832835144008004442915478846897266380165100943364704102813648679218993867952465877537939699015950599433108856469671462494335840812328097158676786011494869863486898104147559685275077700650914917467551763828914284716615098487204541943380766297056595602227890850118258168368634448633570361509614648410336088612342925028834484403049520888111709342532400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2476177510334555939558418130445,19797979183146072394007623774644060,8564101457212512303560775245461622608483264376,769322778442371266917030850131144005177893259259586497,29856974723800044570508589658515394,3109852884902137712962876286925,28383324380021116887533164288850421401773059860832362721767884168450844671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16890342936303337820084380988759386217411489414609003940636131058530142147504959609188603037306733292470168827306524976225585391275821455417785772959890602388004377992628851358111379605991836309970479689539850288511414971639916791496913971599786388496025144029916774770542645947646773316374165589226716633282374047086575885131600457463114935107845343136862927178919013841111279011273551415138117846736894300370611634858618592118445998856655329311692531687224966016905861058710883772046251488191900498156489667137692686699798725821083153878971117474899866421702539160805155831553354055740189024143405367874939540196580948995749684971634242558605284564688601794551651218789192471948261034968857081006390045757999268805077702428233591234848938452054375307512205650025545615575170536829596791997665306312690394422812153624888476188930875947924700122343676024639189421420333047942096073744893642514170618633464139231222793770541798103395142290401947366346252215878483772279416284384227816981846950068889295916139987349577920514080726635559445291515829125151345832097069040237161864802806882882004079181114354035875437864794023327274640217967502545788742521621797249861713287579489348897039409514317014067402668797014779057218654453726934888713452598802198785989703989405555357255488145712407438595277822266114702379493973863853143413407887206299497577275625357395629791516843726914974513887338760344374723686225353421651867306981922223748826148083079619453215051837727871051924161966470362100150649990585565824332402737783121239734113866345434397748687039133492307846564785361823497388015216423302148605971173602895085506623118192170030425828369035649088538376219598308430715767188857657607394445510154467360765727377291918286544719929586525572306277285007531120935075924997709700557725392199208570532880531215257845101969091539506870012897969942033220136694043400469592818032441076990088958562122356617874596360882742253148648357849769136335552906997946618925077014221762810683969763982324700995787061919931664602992641875753604519854237715078894667711921746179672126043682263549985045508055802731636778461540943785118387675654099359975904046908210316955862736846815603818597501384230504420423321991279962232706139057425191734390598573119195333669486161901556701148388516377284337136597989006120762065624969654617454302404095314687245651687060151113003449993133701459296401776223664305767655836542491555744625030230920664927983718868970239237897307653645976671127175963171016367346778995212195599576705802751020291627898021457357108016794583943421730034266240631174834871922465617925079146278706545937168976401540675591233450208587216190175988125785372454619287138978842142159674494283060813343589150439075541717535021662373419340314212895274322039992180168850002936788205802694793448989656866963576448984058635759052084155775694225182891585509019504112122725785901718218300467584519466759354797088883868693)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080409486188720408187519901994625222,93911471977828523793582867447649198414027425753295,3723878398533872721526152505553,276871759909884330202278098,3367348036162021218834153351379,81756933848534357692519516704634185945,3783299521305122776650426034404,299841939787431176589813989,299841939787457569163847910,167502525319324692124102191981284436201,297423793991242609478183146,3723878398533656513543022618859,3723878398533818643129607956862,18499736590530773621099648954542482,379619974628471217819822488,769334106507357281428638247580428216301922479363762678,3723878398533656460770491017719,308310325320554328553400825,31140950614475461437946,20690147664607154918396022307564028,20284846164661863190820631143328253,19797890041791246993900453969013246,2436545287220325404174139763199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1861629766024698073700066883188257694033687666994097890089201381421368964881638552082896013829994118226166376756036367048226222973555795109353520563471342556316485513182141511835560767897081156202453229452196592655267329748783158164538843626879524949234681230964560082932480510815759039768828026167019610838620736143104236027429293428276997276860305297649371344647042705311511421734689932762176612624664545634486688182685592740566038847356951824613897449957874073902729498928908626723934197579325903897934951064459379133779286729015194350295233781429350979364202307497452675702989429862054763759324612411182394551328600359475448242843167039430780293620404831489248099874259321530318571617423550847602162635223711776909164010115650226887619415309682267633512192524888372687008794533893471041961069324207319375554001092185423140949967948948214048143427773983844306771711441995755565903109436205705027153365020079793148915659294478545418393558127763566345985267104987155544837988038123889582758016040721631658412258650887034069390057647281226252615879758867005105840516097748400032453822275077975215978313906091482513064855324271807737993036890320346982925830837712905072050384889851220060835492698294967923893958992802154142949884714220564945017896590624446955542229470500795714797150146901839273366122035982492168624019162358121560167987605226736775362268677228478852008105050589340040321891215474695905342645989419064403026445336020506402195235138238958890607197547054126328814509137893937040468172092764993379408897873008613723496505474982642093408571306929488842431201176543967534698464344382825150508112709384780944607761817871094824884630858199227034966514787471579780998331571499016731042364260972466486544779998536919960648348421963093123978961059132919609099230803951527265415714034728665168215203958205190085061923732065905840439056896317310817622851106020718610118747727545368147895484595121871251351246656655863452842657121331352159613387157691649912896212606660038657538626390024443456960015134414530802265986253633526278839384262871730620652601566577518185739897074228496918052188287565089625581697736463155967127613172505875317490086133429119314983744700642869231474053804436668871439076861695601584160828482500244492617589124812790830891486528359305340377151758797446338251539901604523526991794297040088471371095660840657136438312183498100346107614170627336332987850923817978568648963080653375856566213478982897263225316395271064866387233862899085987321372583673984879221058148501640834022032401996613146267369324446681827320077127537011224904939609398994982798718210469611389226530733778618495095629919553888849694757050609543284525662462424649534259635330927535569121752005287147874955923019456953957079231633561231261226041205729956587574610252659432354337854768499752482914823323049785216637615316978257488388671379221635398250632763676114091026820015254948033232137834595158245901285888220)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [279289906697023172663290368,3723878399419406447471489755649,3109856503562993133414639053315,20527700220892117985382016909060631,1267801728500530170732697528859,11240904191310955046574582470606478185872337442,310731128745075759459641891,1388518230497209830032462206716756895017508,93912765622524450502445931227594882047978865863214,37634745028553745443375,696981374102783361977044017006524458641970,11463802731668520921367863776692287719791831603,2525629821499131894841713502772,10385831774383895787981550281206329,93912765660636075597591039135492838080336905546298,276872350151616285113723451,232141652212138812049336892,232140471224095774313163325,15578752650219602876309153001122366,232140471224161745010829887,284125905177403645358385728,286543756528389333416553025,305886569966517757754616386,93912765595289233482810897449732327286364745673283,305886569966530951894149700,232141356848038860350171717,232141356775963674126199366,475136182460442759760325196,470300479181984243061500493,484807589017359793157974606,479971885738901276459149905,2268138292737368874524654053974,2268138293327772738289067764311,18580588900150483408262286074587736,19878663114784633073274879135328857,2505822780427843926286019209818,2505822780870601839240346479195,127614487970904789302870812965138999902,4050771934844069234673156008543,19148862829528684230178511718328928,20528254824074199089392432874662497,479971885738956260898908770,19797533475160657814053705651464803,276872349863344127520156260,295009336624980509334481514,15577900838654786720336648629004911,493270070439323704448002672,479971886423562783526234737,478762960676014545556220530,127616029998616332367294552665055308403,18778272889674375294321554681001848232334666357,15577940472081513693895267054529143,478762960982228530670447224,15577900837447484358381668963330682,127616192158830149749253019072460204670,15879176011871552341766974770895520158800489090,2416734624242149630103517407877,137389718092239825230416955739588482111775009024654,127614488228438632829233309186500209295,20284311305648150221969555818162832,270827720638989863851305618,297422908529495077502528148,37634672962161467304602,454573966659204268369423004,301058836402119036642306718,10385792173607021534202577307347618,34156647478486546852598143961934499,3050430551729400572706068671141,93912765709636736434206177874218781550511527996070,93911471977828523387815777513320499211253142432425,281713514368987754022611626,3783299521305122719464814521018,3464769504380833092105464044350073018432435497233995486559471515118267,280504588423245939216591551,33945864616762796944066,270827720044578493034310339,36454369591613561252549,301056327482821820817910472,51629088884306447313400866804573420238256625995000672018148045,232140471224124361615485647,305893211515041631793326801,93912765595297873464783499402906202032256567913173,2268138293327826854052363643613,769322778442371272234510829871392719686324405830331110,36749301304219056876263,1901694740268315196471377930994,32174923050122514115319,270832296386564773354941176,304685908342177009932184313,127614488327484718075958299018947341052,297423793991242603572079359,257529536695482281176869633,15416493386689754228425211498801922,28337495925805704817414,170826001006506327374966314480568019719,631625222361430574600788342190643834661640,1125538957013644744832531775038627776122556255750990608,20690216989249354899680421005208337,696981371668339543485387276937086462896915,169497016033159251158911077429206133525,249917580774117165003100735619352636185,275667556979220712499292958,6302379023333376872100549930308242713236504900908773976867,2466208699613433593268043918116,19797533475160510240076926719240999,19797533475160657814029516395653929,23042055352555132662802367977925418,83083646369913287366921568327295609646,85080734083962072817891212690069269298,2069001871613310600236152527481607106997045,310731423460564987855547191,2268138293475400806665931467583,2268172147087842946219788741442,304677643984516255467875140,1350381345688569809249090585069086472710983,257529537037775644066327368,28558900489821015503961362915044173,1388515571878800519791148287559465268489039,1219699624023916409071173391831347541879643,1267801728500530117955602393948,85080734083962077393206224299293125471,162184396312374598846583753886278888289,308312834077754950122187619,20284846146524433545214508183235428,152370109874884239084774085699173937800769054878567,1355837829613123006331803457340462128442217,20284826335856732030056890752543595,17708838953968984527710759524620870498137189228,1901694739825431200318865025901,236630168525242201011784164345737685872,310731423892980938812468081,310731423965038532850396018,2367224277700905151633784056691,310731128745075759459642228,288961608167623002966469493,11374735863821491471320166058299179445542857590,12489854733686632744863739597915809468383669113,305894244352561382026783610,166173459632335415518696378212869483388,2367219441554904835348055993213,168166571459259801213874041765312342910,4799387233753317582904988334612264564833928386161147047506119425076099,1053660842133496545262029899484429693946568578687806341,939920938442209291912350044526231836372641509143620488,132938378350958520847093678841813543820,499305107032317927720135568,1355837161997308678239088634889386070125457,33832327020620519869034866661993362,2505894113692605580498150894488,11463802731668520921364230652670732964994132889,769331914254901285074260872714023485498048570897378240,20203548103530539125043705811446722,422944692793911712598185189471357746788044209283328318620161715199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9689927326049605472841068597691537425855135436995755885128165723181187216097161564278751636811755146459304428332183126428211705712287734178424649796381152982106394234691598018332615273359534571379347522114124197902900261785075020705471070513528590460785185049083000856633012335304648401597754889528486270913199771423272884316588248207551748592280284382397193061771817004354234441359635216066841963059606160893392819603540979611645542073148426747890692107312932837196311128488022547753725261692301864633598946007917372806234285663979364173570843445152158478931345749888511346992094036133593549214794245432751091156340248896656451810757221167112160512150128156604305522532019387610762457635998443033717737211001612583198650924930073943524052834722406791469078362769982011034176369243175542283182053885149467296038953952235628227683599151892416112612691617519201109265254614457285340141197609050283489025674568887743308647273883111959848625981504650278459029544876838789472621678751392627455325375663998008753636587770685759568678488061673261649949141040213974345980396051873980235081108448050838573987334416246164351731370550476241379753429634787321975735400807877615084708383328287680448604491173821057704728063915006723971672514168386272616185461421323997763336981214651289022775671135586992145320735265981024698633393129381506568475348730407475203410542187958897845525651763808016003228883606824093790904723031189985053818193812343464312060744768786030138312445206902080846824470882640333040234161049246085619519040409975890789932615389025152147447699648020135862547076143191289892732710908320733381423881496864487402255398933654387664893837212743147724882853883656600353956574053971971830858708820619210013777878497404847641652747934290159515906675623404135164543761177269600732513169256447745868572322237004192037776447478368259838345185122647362701372274327519680838142112475540867494065438957668586474327099688922239257882728671502839973774886455420426728267048588287130550094879428837371416750057717581367135550294517565137842807314837238843264653630665871511799597523688759531376508613182638171364737548330036050030786662343744346000317039627627290249329341559287065374109001901074493925814016771545964914647978247895256290115028566854029766045500522845566258898461555849750951222404806770194590915789859353485407930023516972954587453996122044091689195981378711548682508430608582438950124169740838449153561986942524260330855680660548669126562779676077923655094846158101068266730287804025669993635432699630393286448241179693855918575369031354372244613719322997645117306676550461661807597290348618882618993527507771388880719770779074224369483851728437877951497916491698564190506441562875215396883709321659935561298528009812783707963595318514595084913008650609930218979421846141078574293305258408945020374854609037004927478164251677767516146659814616714785888995666632737116395814844496031099551171627936366345633534454410899009882602730495185392191856008391833751021947427628038397953523020408512660047126537788379664702918627691522059639893361338389181277228222359961059760919952316705887683840272865527592402370644214165267784715396287068943080775153817398400129450273710942644552882262310440876174194155435141357415644004787928657538382574656833561042375238464893475962846157413140048284486156734539014487840356362907838608768610290161354891240096906650621001996808898985187717068744198125373321484109488423128627923660615871167702760330947872420545940123574389508562378573178557885065404312465993988876677902166548585629249532304708647342874565537378174790646018397292895246296963362110838613345881398920753351778739857070670418984229178456899197578760289770596467780001005538474627739916452536)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912587189319004525666610438723570007081443306594,232140471170096582067498084,3050435385071369669202605419621,9456561423273702812707243000137122053524204928,6302379014198634941197428556860973678267394724142903111063,93911471977831183060870817794257145564460221377944,93911471977828523387815793229945783465852128898457,1938474340153106203218856338256224802450843,165507466064124594363943468190943686044,430395450176852902573911455,15577940469663661874506628298223008,1377626535569432921160978983993820818976165,6302292200999905462145112718306443115927597924465624657318,6302292200999905462145112718306481800667499160539075882424,422945496140238414563655278851992535881957223759664557572408389053,220753408555996937443137090498972574525332592450503216238784382897833198398937,16227829388544741314335881478286810,33650320221073265667547,15165552162858574738536385749297112021865737695,93911471977828523387815785976390865764882941128161,1361283676712061783007394327969698007756263,618748283204748769496553477211855001192807437690936510396206558705,5575665473702500919463666415551081361351421429,1938375978011664104218568106518141158895094,1901701996184650253465426472439,769322778442387607116783004390202842062348441986444792,6302292212326944575757566355491093052902295750943481703929,422939670205184274317589458397971156044600650936724944133649509882,11463802731668520921364230652670732964994133499,2505822780280269951706110242301,6302379014197564363864451867173447651563967781557035249150,31436639010990706175487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 751482957932457302994895294607620108881307131457125333000223738127125801467959237197593863230930437179927203451832281265109031075374167089829099111384604403758841716871731244105392437473077160647025175438332250078424962397957289186964268872876505652648469010883570929015765406445987675751259494551347921502971138287781466898417675315598336237180317158208948361204205336412632521195861908036243380820743832989015930247736382604875716227603063540782968995746178890659185053084147300756833178736311830408435041920940025363219025401592318175922801411960706220705489388701541515579041912213848370170175703911603895641005544430675673159148192159757583439521164493411036218315220632931052065586078406910913177465416113148653145297577268187756622420927794875723645930772702589182309323002126268307349606843675808079170452186209100790288178100896856712316535446625036890874859817991705324546850221219182609765226411590266462383560106071387861155274576533181414505035955287802662968578687346668514169005241556266302050956405699059792771177746937953211714371407599600615229011528683824506614043765156430876524079234395936006214966758505930891788869660242299639831105442863578563397639901311592036186723100782025336830075369676368518038477267411219620977457245772143206253357049642707920889881656447613787928448619817125182004357611753994776961957404116946659669889459749867707738079536458323247849510149629297960829146458126728609329832647549366452841923866377443969577076363654373294424609923133575698385411191689997526303569421020616805828037309813868752476159323831319134232490162838902242212072594394082825075563809997476136474462436402260848195249481673659809559883289805752077878434365069350843221484116342104211297852584316808074207991497372582548465697073699432666983804961053685946508603569784165569405382097261362026868791692186186053677100575936137121628187138210415825462840061050410468861190543972536351492038851393405780595116327474605989882662055969338040226961082844657841035310602819188303679597765124490332429936521393915640327444914807585848776209950267060025820744759938751253285080064863872433345757368859189994099065977694306280916877607798499328955055943501968573016225203397001081886875693794161732122754709434907553694093924660324411968201023870591857961289577700158663334756088340778773000282295071807966390423693698128343122988610056184641619604428354097510283599718881987672569706500709233888706633476800040611752738988071153888959525507684262398486032464605565683576597404949366713928742999803137938707947419545576135196872299733561378863053534136899794916643658251380081105161409489691241886941357164110442711648071135460443202834920948960136832124688682758931013210956543779972832185806840650008161718203684961143811407876659302806375465145470433419576079618349290591878883604742874911252616950065833107557927628514233716037659758548175005617583608471714842532609101799283678455607328708306075208782235171997961323299824)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28885518618802798897955009057828352,34156845569445014745286324091760129,85080733846228018282989938826931908099,236630168445999530354504638092465024516,232141947287973219868356102,310731276336972361183014408,310731128312659809039592970,16771837428415488374680527273848826177115532812,769322778442371263592986849334714259755663630701342222,93911471977828523387815777506678914695995813899791,769322778442371263592986988043241043042315027698593297,7700026920088667995655928451391196574672998686883197136402,93911471977828523387815777506678644455828915531284,93911471977828523387815777506678644455828915793429,769322778442371263592986849372191107809720717735079446,769322778442371263592986849372195092738830187717635607,93911471977828523387815777510663501487909624458776,769322778442387607116783004356348048289995639785172505,422939670205163314921225550233200240839998281548491898709183737371,57052602863395154687131008026381349211521602133621791897071132,628634369274411299328164197652708006453127928349873328623933369886,28383000808003156998837691778884759036945461170783866669434343829025697311,51628377710591224965969915134363489239267427323326466066427424,51628377710591224965969915134363489239267427323333067162955297,51628377710591224965969915134363489264655607513102813410274850,516740059376569288461626293236813193731214825288066013646264315427,51628377710591224965969915799951201274413852674035396746587684,579269232554775118063515122175986355241091022121226564254378274341,422939670205163314921225550233200240958840525319888411696569429542,422945496140238414563655278851327272757865661283446714667904183849,28383000808003156998837691778884759020992696930886910784512806071913033258,3464721778320697875834679707510378369075216294016412793122323625029163,3464721778320697875834679573656904522807101594372615208871098606825007,3464769504380833104083567203803453952615893326976107583572097046064697,8564509838593468514565907369591311844367674955,10323464717799236672552021392432915219130821294913808412309,422939670205169306713098567935699077838644020123347125030280408815,51629064364377793236139004008144016221323212713237579932937979,6302292200999905391353749406169092206612290477086097714940,6302292200999905391353749406169092206612272462687588232957,51629064436225214128750494076329878920540308652967761906642689,63078620529366368220484152583837031244000407208579953507348427,769330087377968962302586922500934467520492044098121681,345595399318423523874218496081466989254855294215777620889344883967155959148515,422943688334938623200175216992227391842657079184012237563273064424,769333375756538615977179076398856201781059430736900073,585851250784059942232714883640186209056681188910583719311526408174,6302292200999905462140459446339614644098511391756232077299,118398997315759039949012539321559820054851183470028122161473079300252138396012539378207378234466185215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3099468304915641634835821090615015811165015086367556496751455655745084543566575802533406852654248937116559408999665601787633573931439265497822720966910918713588201386347184714768830216572203085369081204623098752919117594781482064772893984027085910179040844711943917448359295580890980427733457916250167051622830641793892045158553920885993959948683609760460418487104969475015596707454378669078268210327602592182719925852401256470946936965329158384018632115686674906303980537822578329955844628969472421682393986202436357852367401150871202037796582523610013364310345325180643517669944619766934131712248809074956964739629762229083847003294430959020462249898442793026620941769175740753242165775342043775195184271999643134067630629253771421843641871888051378760925019977081053137919341603522261349870401684212074288630682140730103524757173782063404673571708397605807695228937504931496894412150009416445562406904695563522650377274041675597307463140253595390823812204626677957291028426085351455965500436043593531275564878030792466179721735194010418987855424028297321349731580330978054672920338338341354386065931048614940909353890974410382497811306810628234401188789356929661541781807157759084843430106425236040979533487034264320416370033387467466674206352843349649638144547774521306896835571727482207550613830841648684377947845814517882745291489928953085366287642328825927135018568659228717281105197535479570363151077333370163056427318394796355111015097052791981110361122842041857493441159140356420386731099346282768006246133708530433449268229038640425361668995031795113783184872492403444335988342109304900751608887476485670548661658634767438976720724029666088591221104687367697977842495819155376936188661199675301712246064717728684646320027363584657828979571554688730588711113390388206142759590405211439691642798195532209231968391162011945149661817039889763164346645734791495495495294125380238596734221728915004325776685484391109299879380474812634262622761793999345335289466805566238294167396330388343315774775961798120784389487161045700541070722287815660139677339582978629010848228637051352124163242042990684084074165872331566999481168439815985432411938318509126105052536893519406806433287546920323084373586957924647941761372543175557603090567187005694007144311050710680206475533251112825742188837731044389800915186720275923672027276071963138231201043941290588907715039448113125216182405358099633492793780476119417997390492838286435733373443601824870139426636220758932907925943602342123862432260466114437103742137576351223237224407750661879015110036685924544919746604715963211752955389516164906003402913766220306086300835230303644238054377271827761671273702858224200142132046085035767961286278483134654008794399114935333290654252812431436148723180667815397795179324307336715748982817610514721302346240648170609919827454269825037622955048752125432532660939831880078270277448615840008238436532508701913434053092507187467113790230788286964128339241940352346041775890104241190400893294909080926741579416956598661103358368849302346498026221427843101637455395143011222798784614148832281363082153988838064819140472258)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463802731668521050124508194748367971873108307,6302292201000039277505339643515331624431402270393524728292,127825671862579504742149825532029951179922545238087735311965849865790189012453336334086655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 216420121264520715074744889008201279222178559298731096830457589228485886294576339729169667455615448152541442323891975277573523209159897760977508548230094223975420937661022368908925730330528762677714128569479778613774067575440449988931752510548722374943208220788259736654021193550626304889447641425981298384207849916348953785668841728438445446207511498620731495450239304456469432960751758034801821552461646563256868979650105871963036656338731379792033409628351196753552432177628603687822444635329234960670475079397526749125330204816073228971177416474144084469617956971535807321032234620606530545002787688401348401763679764415331199994961959861932306430629941865973219888074238235849865951041305136284160289328915582783106524581691876232668158255830702258876803538384055813281983211447866846080801366967704611110002794050700852998410817874408961446904816883618349641946086260758864710649113241117372552137174468339105983304205499536976866504298294014177839468273385698604091060206480778588329128953808150956079330229939569895778283958206425311035132714908398303633840093756562957073782218497353350128883619525966897027538420610951089882474954767694014568713197734887008615839495556174392352562798131173588894837651073541649279650789116468682556312417708299581700766022414778901896781250356366671941246409262632496105004316644688775260790999922103359052380087625563008019855303820908405738666439911786263538332614021206892558450563533075828185015552703060224150999776759766239714321066536777354868631030445471293867132649371529915735958239318443067059259428883022401248046814687859346580597802846884709892066896312109037179045149017231107474504827691272491921064499842274284950820765609887038089259166985526849870519674110078536911859125278595696528436943164420968760062750133157694776799834438288243292231865518128675382402469300836867852205242592690439817465882368817080463968162901300867424702883883807494794460074366160147338869022520686865859621027538108983162582988334502785229554253055256618694192569961428793999383652897304732683189948610048297079922810450721805219610078977640926380891851328915207722663666999937113626618402013862991172150542308695677010916889121270764998093686207397814242072858783727528821128954643353564018378448592477498317995399168803903171530292902704933339658247796696484534038666968939011112412665659103411671120981710700952770679473077293491092041124835545337702638657218419952382135318754130465867506728214389189919308521278566968851643758152123848986752526686838553348576071047394135013431705541551850873202857542779580334673442726466765581920318474949755416277279345309471583210133656798546139966600641158533141245929476569209578615099395266985122185335787682372897343628978705266636850631962966716627979170337131997)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399389981893129995283719562093595332620919]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 120 s17 12800 (Replay.Compact.unpack 120 12800 2325002228842006887742263254057448946634574905405571407619351976153231110274026247402612015797045782217585654018069265448942181233477461556199150508004249236498727122504933400846789123229129080244178037747982981445809136957149984636000001316911756120925391728229882121843107201995562574152837701378941742768791256592953982738355869564088846427846512059465432138844155744998805080983551816071478131081008124531009995778098276582522388457745611802070187583817748221755151022595955081383866460549777411461051103275630969048307116889466570640518942697590820012826051234015482709680721671379657713183544828311164328365608776119664764440816422444961605244735032194127896)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971885992201677306595081467905938113970397677690552320 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12919
  rw [show get s18 12919 = 231584178501592337520581971885992201677306595081467905938113970397677690552320 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (231584178501592337520581971885992201677306595081467905938113970397677690552320 : Nat).testBit i → i=29 ∨ i=44 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971885992201677306595081467905938113970397677690552320 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971885992201677306595081467905938113970397677690552320 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971885992201677306595081467905938113970397677690552320 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
