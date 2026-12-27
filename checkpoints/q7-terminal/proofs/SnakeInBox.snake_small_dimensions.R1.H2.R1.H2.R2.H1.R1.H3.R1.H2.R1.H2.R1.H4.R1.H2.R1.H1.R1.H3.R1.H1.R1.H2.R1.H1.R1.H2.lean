import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 37933755179011))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 6346382602072256233604) (leaf 7527046286980976582794))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 114909770817677) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416425328771) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307817394327) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 120407194820755) (leaf 6862900449933387776138)) (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (.fork (leaf 52229017165847) (leaf 52231030448159)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 88521357615255) (leaf 88521357582479))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606352326807) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677861009)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 8264866511433774596240))) (.fork (.fork (leaf 28040029822979) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 88858040197222780681601030)))) (.fork (.fork (.fork (leaf 88859811120685952419553286) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 129204361715875) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 130304007577765))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 91277957943850287122169894)) (.fork (leaf 131403519221931) (leaf 97318524477583))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 91882494649641645491191848))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 132504104607889)) (.fork (leaf 63225878454323) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 66524279119897))) (.fork (.fork (leaf 94298575369917379513745432) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 34638576050203))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735))))) (.fork (.fork (.fork (leaf 34638576148511) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)))) (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 42336231399437))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 1712209)) (.fork (leaf 53331750395921) (leaf 101553901350691461298487368))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 101553901350691461298454544) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 1744981) (leaf 48933972369429)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)) (.fork (leaf 123709890896033) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 63229100089443) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 57731139018789))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 61029808365639) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500738633)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826438324327))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507057856689) (leaf 132507057660081))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))))) (.fork (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808609)) (.fork (leaf 70926889590881) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3326217)) (.fork (leaf 3326221) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3490067)) (.fork (leaf 3227925) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3375389) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3195173) (leaf 3211559))) (.fork (.fork (leaf 3309863) (leaf 3244331)) (.fork (leaf 3375405) (leaf 3440941))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3408175) (leaf 3326257))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3178809) (leaf 3326265))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3490125))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178833) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3359079) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3244399) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3506559)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 10201686040) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12080734260))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 16644137080) (leaf 83572547584016))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 102264245534736)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 102265185058846) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 102265856147496) (leaf 11274936360)))) (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 16643981391)) (.fork (leaf 17046683727) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (.fork (leaf 136355548954736) (leaf 139654083887216)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 23 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 27 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 0 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,81367350284302,151736094461967,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,362878838411286,433247582588951,433251877556248,50583172648986,59379265671195,332092513292316,340888606314525,340889143185438,393665701318687,393666775060512,112160119296033,367281180872738,376077273894947,376077810765860,19596021797,23354118182,27649085479,57720213545,62015180842,62015639595,62013018156,178140481753134,230917039886383,160547220000816,178140479787057,230921334984754,459649822396467,477242008440884,442056560644149,477244156055606,512428528144439,459649820430392,512430675628089,477242006474810,512426378563643,28725121084,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,169343313154118,459650896138311,486040249208904,521224621297737,521223547293770,521227842523211,486039173369932,521223545458765,21745864783,25503961169,29798928467,208931102888020,477245766996053,490440443531350,477245765029975,490439904563288,208931637792857,490441517404250,486042931925083,490440978436188,552013629591645,244119770468446,244119233466463,525629111111776,512434432610401,525628572143714,244120305373283,525630184984676,525629646016613,31947657318,33021399143,31409672296,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113761120410,266113760596123,279307900129436,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220758712484,543216463745189,279309511921830,274910928015527,274910927491240,274910926442665,279308974002346,279308972953771,270504289996972,560818852565165,556420268658862,556420268134575,560818315169968,560818314645681,379611858025047785011482803,3723878398533908715133967536309,309522645737434884140306614,295005647204103767823323321,3367337155829698736959615799482,1851340786573205404646491160354512563736763,311907879299243541086212285,23909610725211147210942,2416152768,10469216449,36780085443,38390698181,40538181831,44833149129,3490025675,11543089357,37853958351,38390829265,41612054739,45907022037,129756600832214,116561923903703,116561923379416,129757137703129,129756063437018,129756062912731,402469848453340,398071264547037,398071264022750,402469311058143,402469310533856,391704363136410020340699361,391706724319651455163306210,33650680691584670011619,31289353326164871090404,33650536567599693697253,394124871286943072905269478,33945864629959086248167,191337842970856,200133935993065,186939257491690,472847183614187,481643276636396,468448598135021,481643813507310,226526510551279,235322603573488,222127925072113,235323140444402,508035851194611,516831944216820,503637265715445,2357267556681259372349974155511,2476167837747515523381427867898,110874169595,37635807919851809476861,257527913381994995692802303,111947714816,110337102081,111947911426,110876397827,114094936324,25475964284228668315065503156441351,461828554846805744978694409,473913975381508598435877130,2476177510334555939557612818699,494455678061052546466844941,2535607095586705494856107430158,2060145022143449308805405741327,113021456656,82956423441,116241895698,1911606725867492890238977347860,301056917940763964056211734,24989077512599129068293972283920663,85080409585215455019622469322819801373,291385511383846930658562335,36750364204313750999329,278084965896596592349352227,31288614639056880046373,3268312835528038054057002471719,113023684908,102284235053,297423793991242605182685487,309521760167592166357209392,28042366043830084112690,2535609505025548435034754519348,83086161844304760700203810415336296759,478750269027835068952154424,102285480251,3819501137640591677,112486027582,3773396000105323967912179667263,37783490022612003590466,2535609512110016986025940717894,2198811231504886504404969623879,162185370026511246986551563982979010888,113022505289,102285087050,27747218134252147839308,2535609513438380717716632736077,37783417958417406103887,309521760131528172886528336,2535592580064073812629827588437,170161387127468202615645079795671437659,2535592580064073830226040197468,20771653705709708188292620749050208,470277161668759962972721506,67797605706495997883648211980384342374,309522645683378482124132711,309522645683378482929439080,3119739471842978618173023195499,309522645683343298557350253,2139382857244862184151906390382,680645826161727554313344698854611398824305,309522645683402684265075058,20771653687573164220604610439745908,309521760131563359674536309,233350725533615477018628471,302266581756288517379789176,105505788281,3723877189608053071708579172731,309521760077484981921517949,309521760077451992008266110,170161387157184808187556202357419348355,309522645521242299274334597,461828407236833154376339848,3763492480381354750471275680139,10304702164991478401066422056653196,111948763533,301056475002715806500065679,309522645611327497235796370,2535602251470738833650763174291,10304702166201142054406405964435863,2535609513290716715134036709788,20771653702081897369456455469699491,3050424501049752422387882791332,37783526058004213338534,37192671763905632932264,106577957289,111950074282,102284038573,3773381483992414502928971338158,2535534550296548722723844034991,301050276302176920407773618,3723878399419406515654096589235,1881880445346907620353327534516,101211345334,308304126367774272855413175,34536232493505190302139,297430878405763610013012412,2535609513438380695726400180669,2436495720376259463441191571902,2466273982050450724810612576703,308303240906033336071000512,37634654943360616010178,2535609513438380711117683921347,309522645683349892941976004,3763492480381408740881655828935,302266581756288516842918344,3050406367162458202950262493642,309522645611314291016176075,33650104160455031427533,23041728504950476403144989771960785,3109780340941191454815375233490,4159629665732441675994727584211,24989077542822864908519858592584148,70456386216624323759461067773664432600,23041728506159402222755218484400601,309521760131547963826409946,372358007887384040822149596,115170382301,461828554846790351815905759,3050356800613450082208637424097,30992789678531565930422283925426658,30830520495764186554687255288386020,1938453072505124126963317885601132298506726,30506011840789780536677421177147880,2436528362258832773967503987178,479948568225676996370371052,479958604479581744309408238,400169500385016218778800623,70457359891139638563532955323616924146,115168023027,24339961175909507221069350174233076,116242682357,3773381483992360453135567294966,3060338910847023991884305273335,25475914766627096899847914417197560,25475964356764217491943257934303737,696982703574227489305465605738508566008314,73112570400034631188710815710216786430,2416735828444972180940004954623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4998438454479331330356709214790554154732061920959837400821245598356935035473644766669982104695193233614430785119874632803228803757505293612704732199274009971329628686991808891800982710789861555051776023186635859267360919993287313629119346333927381368985588236979222689889342439987999169907791992033799781393748526630998655921569294829646647912886220831990758850738565910132463999559851553936767545399115382785285286427426118006518520041425936802742941329574268396180309344316658427353347377404702209246023872902078928978653726296298719993463824559057731371812485788464630409481371441383282425590432840562668363216153440908836469011437758646304457083369019521256503137018141716874397414642789719061176446759531210327545962045588310079978927780522245840408768557079680228749160911150963169405957014466292407416756273531778642619040376270333897980558754435247844968844632286267092889797647738164054264596180643838901369855331334065092092716854514622620655303747439757877423910178215520679965695792161661815883972044099920534145901842016088376678711252560435677411566610149482090646859269269721363122086243150389355448378361951677343116299517442795359931882263980007262082808418879498394384525286086091421153175458285621828483457904816169199846737219030569484201014063391940472378526021614616227660646226942124503060124762905223709268592586475909588315704937087036153318250246574030054608156406333701337011649798710869225060180193048197284115569936545300796971510093171804705876495609146286016425998055146088789262197864452985825946969575027902870205530471218745515269653050886694625155724864792658930785948044870165779213779956873792910622481160475985604002910105456357328293175797155316840628384865265464546506208677458831295580106082461471561886112277359164325905629227478346756293025224319381149967382740159471391042693266809409857587747760783870235115835282788022060286006034437669048140258301017063523266543134242531234926209732150811591784959603056138127765471467048662278425248658718627410296504135427657322855920179844446720018678638148563371473544263293598212877592566136079708043986714063156484765457081574976101874352466436394084181546825942138165069199767708795593645505431690068576050763754978289658729933404740471464507782289735409686222048660001280703208862650414452593724884822850457397943195324731506907568245322650679874018142282980473406238784098961587136719146698088517016684939407115512177648966044836037222149585471559889974485052921689581349288345768732137702403886184867492061293876088881458779054851161453506944531799654060091995465766542803067131792743436644000380601373736521087670415116412470116863795434542842507463505529389644628784466500707784115356628959037118944968275633788622292033270324606533103490825345884410040842332078833522790128227394261473371557305450504933978022867926705117948509371605274412801600759681047023358412745309342751256971220625459488196927239840684508423572305211994437350256383987808949252676389304753820688330220361994815435704326770022819340168427957838027856016265692644030985757184327631983437364443882066486074795035732592978269410831843690378256398354728684492434309060795580438290191159018367930720008084211638134518860492720858273080911241311010244094243491472748754347699689039044012201487530599701134089552364409824268443851630890678142430279556143677140656755392736520458112294388462293652925424576872040523459758818666207696719624703211640076653816378948980155787024022953747575987238115388694770787468003416742489999762438681597020943076174814739411803971475297778567268702558606630378678615683256478995683357829519610717740838459890978530253036708801329757400243034483861550908005781744321482506938108283544912718584460220626504703854441720268866712630025864019301762472956630444521415890825020743153071667432301970886688577421563216824901965805364879026241627109080078939954574705333204914324023105853780297852531613852769019314248723942688977536439869232251865779302842378653354943900590154247262449377495740986444761665018763975014355986428269025780418915724746027057467975770528291852550527710607139296920365884356159358863570210414030503524119457414179338175574139114393402931841437420813802610420433662439277948774529835392579602478676114029568394504456123101318769148667533798470568010093452341578117016005793214331883272621837405367903689923420027506488063819778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [19797899912666431536179420566295040,2535607095586705494845100036609,115168154115,3119720129029576518541408604677,2436488466673677722497690833414,2535607095586705468456820969991,1257898213499594034883698889226,3723877189608053071699988222476,27585315141253940271372237661835790,3723878398533908688737902826001,116242878994,295006385145928715806052884,1911609144309554043844301951509,2535534551182082505856134976028,2535534551182082530045391049245,459410555597551108461859358,309522055369566930322854431,3763492480676610742045980365344,84566512163,102283252260,3773352469772257303686535320101,3773352469772257303688145932838,2436495720376259463445486866983,115169989160,3773381488715303467134850044458,84567298604,3119749143249625618192473395757,379621450313938518376616494,696981374102783336583550534367036677165615,23041728506161468258095874416710194,85080734083956028483959120700346536501,3367345621852282965716307153465,124241644672736649911964044204494490398138194072122,3783299521305122734857977958971,3763492480381408725488492253756,3109780340941191465814249509437,3763492480381300654490599133758,36749337333016075899457,67798417171261757632956485501488140870,305885979580639835958940231,114094019144,113020539465,2416716485041508486718147039818,309522645737434884140307019,105504739917,163514598081719703039442570109407990352,305893801864919384413311570,307104349844871064906371668,34831632655246777520726,696981373615926283982748220930853237166681,2466271563903663596975080739418,3624823851101936661010415194715,189424401348636873194902144500269453928,691534197289090745499707799550777822417518,680645824944624516937202231289189549871735,489630011036498777707057786,3723878399124258614864468775552,32470161148251430589058,2228553225847625515833628430980,454574999821002989960434311,379620269776376397172642440,2228553227175809090343743525513,114096771723,36601258895891119215245,23909718829193849737871,83086161844304760257265753474571834002,23041728536384761322409794609123992,23909772878986988360345,32321614270791040504475,3763491271455481050852513190557,3783299521305050712447506158238,696981373615698460698393135481845781009056,256314707179050564649095842,696982703574187872805471228394173193687715,285338963446067922303619749,3793203037191682791817545257640,3773395996563116707419159270057,3763492480676610709047746138794,32026394321216353145516,470287197922664710911759022,459410703171527897864082096,12667307891352947544290165751125940642894975668,10304702164986902995967419068748470,680637185043761743939122031412482794525367,33060384698677232177849,270826834600862953365213884,2466254643221563339705142219453,28558900523671824005096054224491198,2515763782460643896209788113600,2515784337298990773601278628545,2377133843235266624495679705794,301058983453581488350827203,278084522940468074709783237,2218658173032152630233998299846,2387030109256473972392024347335,2466258271770738309985568297672,2515764992124405432539136922313,2218641246004390487587191788234,2278072040624234737382498505419,170161387008599358048277781373330395852,1393962083348219515827363953236592911717069,170161387157173929478096797224603488974,170161387127454899856350316260863775439,2466254643222374020623417742033,3763492480381408751883483222739,188758245818256041771140290495912907477,30108185147923100734166,32174472685761461818071,27451601799733551108824,34535655966782998516441,33945143970446965805786,34535655966783267246811,34535655962384952005340,29517817271173190390493,31583672463447323906782,29517817271175069602527,29517817253581004346080,25385530408289024742113,30108185147923906335458,309522645737445879256584931,31436639013189729227492,406215605132538870822867685,355432160788891122726408934,360275537912893099765469927,442483380261475680100225768,319167042423477278177628905,355439244482743809678217962,309522350535479910311269100,406215605402765844656952045,406215605402765843581375214,324003336069786156507730671,372364058473490014717514480,379621450313938522672108273,301051014243997462827766514,19554540751508868847439789883134718,1257898213499540007081870234367,1257898213499503969488221246208,3723878398533908715125376586497,3763491271455481050856539722498,3723878398533908730530352501507,35049271596843900279592537636475653,696981374102595161235098419262847787504390,10385831787687244639828752843969293,493256788495342665231176462,493257378863210619048629007,4090272371908672979719595070225,4090301392622498481251604566803,4090296559280619463344416559893,4209143638755366494641562391321,115168219930,4248709354123799555275068379932,4248740792394188442878695838494,113023030047,475112864947218479671546657,106579530530,109798789923,109798920996,109800100645,109800362790,282920816586794549789332263,282920816586794547641848616,282920816586794543883752233,282920816586794551936815914,282920816586794546031235883,282920816586794546568106796,282920816586801150348759853,2317687329479237153246808380206,2317694585100622522853365125935,2456355958758781259940256551728,2317687329479020945277100757809,30255578934535570723634,34682797512225863111475,25680894517037350785846,24795270626727871910713,25680894486251025208124,32470161148247404024638,24795342688717003559747,278084522940468083568153412,2060145022143449308805405610821,2416739461273719756116578145096,4576066273292424010,30831778316589461103425851427263309,3486308759976618438091416277838,249913038346299138246847887147439756113,155537688445777277236064237862169875283,32174472685761461916500,3723878398533872701730917552981,2416739461273719753907621892952,478748793378407555699512153,229723062631075843718976346,2436525944407211570107343934299,411048357058066173695497053,277154422952952319775224271699651990369,37191878778482661954403,2535592580064181918812093322084,82961168328381060406225802022406666109332215435674762870920042,85080409565402373451361176314947867513,2535573237251068093547565323131,2535573237251068093545686012796,77103986340849304360926145442464535421,3060335275214119078536250463102,167497819305010603394005205443912569729,84415389364680805606876328701983331203,279811905220486822755186768686405522309,304684285551311819914482566,3763492480676610673863373525895,291384330143556117121471370,10304702164988673919436088834691980,2416730997464582686614689026957,203121971115918910366684046,3763492480381300674281539539857,2387020434898185801986774012818,24989077562165678022353925388538771,10385831797359241744817104956593045,279289906678997778231399320,680636517184281176642360187802761217315738,2218658173474874488003027538843,163513705180270131314024230653755331484,3921925832277013384419533460382,82955899807,36306615475246240863137,275660472618516384740184997,27585225980556892053241344731943846,37783490024808610927528,27451601799733551272873,2535573237251068082550569997226,2535534551181992440460926030763,309522350535433726526886828,309522645737421678457885613,95841588142,2535534551182082530049686672303,2535534550886862565077272662960,2228553227175809090344280789938,3109858921414632362678089487283,3050424501049698372588841571253,309522645611320897482625975,4107742508908417976,18662045389796671148174191923303353,2218658173031323945910450525114,158193547872934926567921933926792434619,37045314008291889779645,295012731672674566862410686,2535592584787124932802786137023,32911838036754411623360,2416724951802412882353000190913,696981374102783328122250460749541778822089,309522645467177112707240906,309522645467177110828192715,299849025210844260129280972,144902403650779691568502618205111718861,36455018197933184127951,298634195532335740548813777,34831632655242214118355,19311062657428357257328349210710996,35126023839124121129943,24989077512599129068293971209982936,914746799889189085788320324952080806712281,309522645467170511610942426,2278079294770024729253904651227,3109856503562993133419739550684,11419370057883928557015418172918131317833733088,1328622551013761494998710371054932016239585,37192905966481298559971,33101942368427631102561061720888292,2535573237251032055952574288869,58490900147502390790198005455315538918,259947093583189105867265000,309518217906306064357266410,461828554846816746537980908,275668145689535280325759981,3050424501049752422387882267630,696981373615817302942164531988236096934896,11419370051901022926416222815505384509336196086,2270449032992933821782380903406934020232191]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 89123174810593614725368731566808049423802092986129290602032643842244674613716147224757770696655023661386920070908519673974250793500729248751270498902992296094188392096624257902334265348111366982345952137066983425127697988966795405070899607565032507747466075765318611353893916198467369075078597208410077973099659106019716051416870617000759798657524961269659097481476088498958577563297654876328631042709366475844620627561885559531055254772249225672793053502431528309389271633643978379785200245896853712773432646203133580112546532096814885033650576665212940803088661649144234943048842567466592829819065648940412821817419435201422794995272984755209609730846174812318835647464213677306252297310626835186448423898527563181439354324108543145515387587944335302243873025999057106488844798570599276033068805129315814392715699530996949579540593400527595519617076302337121321813200810136079025835037369170941063211525228023787413110325327339111972707852442774413052124813155828896011034322404609187355226380543657348692064681525632731723767785195540749218378953759470163133262668074353055865641133793680145006862067392205278792733053254798743911962590508150123664026993625111891568998770639667633261811665390559508585366798241860472320440446602984250892555698870247280409153909345265469525695413249184712757625319955310394549410010248988665251135686547002421929525244653019273871491147111042004990535417759073257512286840747078529158750750568530340632513342679033126674907319410391477604034984180548496029775979014071586771492001754337670014592587820188331759604336728433064545536579856209032927562856715856735804483262471839618895099962620511897516071418501556269758021007259165360254963270046805887533683826131298577108223038854401058442358550401660646382787113409992690201560844844315266163013104594971452214680873950782369499507811373262778469389761320464513287940273903145045221155707709519093747635991102879842087369352714403596992464643411884045083612181166095105144844852058160543135915484774077405436596890236900665658699275007343475764672060363634536462481188499019580001715825918208291360140692431572945887251845614106756733063981697850903357237394453345724735020594149733642858944073462045716889535278261096861300894345057512450376491747939746503495943550618451713353741968447462641725894658420614599658616455589224719836157133500788166204038913762559244765163034412009598813420938890110630946713810479708028996247998084407858403907216437829436940200717088890141753078469338470940494811703995839161590373734042644228711512765163801959179432754115915918301521029450321313268961624108676026891243088938690624829476261039145768840017827663987010861932204425707714543553857140659348828370289038415583829960383226069936056023093371917361532243573020166533804470914448873463156934107163093888218285587369681813173251636339018200454854207274981312090615249856352064111285807435053579657011340771352306297890115565578541922883603515709975985164784260338849194534222436429879428809370969586748418556971246982226151049312339799261522563963977120695794655704558177743972895933767602184634118658449638672732053099572419607316878937309385849038438264844589842055946477649899290897932409225354668977501643862508055407472418720134662532660592658732382385212475419574936230864848780935088060725521292736272384840902078467049313271132713834903199130987433490800502785650067227360912620145815884425691670875051019005086173173183736793222706240682770969036592587240878144019341394546487267000046042152567189268757876256051058978026790561474177648480677449493330073069079030286274272683792257646438381248523694870480797354316600314343232192422855592338909592385826712333004636596685371567494933455930182835440316769265834033168244537734878899938204331367927742304096206360121352461721566955789117552884344278459735590615920227208767588861516518410630953159421940840606022756350093500323257068205220565550535783919582524841531699499597634884081158957958606110928024576134988808253705934482305336538303176)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [290175255597023407560463360,2535573241236033231802486789121,1393962083753946968706122509052152420504584,34093618750726335108106,2535602259293131190786664993805,2535573237251068093545686471694,2535573237251032038360120005647,170161387157184803759653009348942369810,3050424501049698372593137062932,4050661917871631396599383659542,3050424501049698372587767829527,18243686561005654557808087485114705637470835740,3423140386208715808,73112408130840983329384587631895942178,3763488853161210035830299431977,2466267943767591037377671599148,17525824341162468728607610947966000,261155133526676654541411378,222466703393909317098968116,31288920883831541240886,233349840089919731243095095,298631686324746573507531832,23203690676168195185877944975692858,2535609505025620494827547694139,696982703330798934589699265315005591983164,2535592586410672580881959851069,170161387176977338606549291504319599682,67798741600669224645452894423341995076,24339485792427016597706669793252422,3773352469772257303688146195531,83086161844304760256977487909752542287,309522645683402684265075792,3050435381382074904257051628625,696981374102783336583550101968689448752210,305893801954896804196717652,32617194543530491057237,20771713137714582828477245588116567,2515764992124333273786539578456,309522350427382521722147929,1663987281658921707677504771163,2535609513438380704522493203548,2387032521352044518912463148125,2535609513438380717724418380894,3050406367162404153156858975327,3050387024349290319090063021152,3050387024349290319090063152227,3367345621852282959114673984612,36306507388855183971430,23041778062448813709110373809427559,23041728506159402168703226862933097,2535592584787124941598610723948,155537363828188413600471696454991484014,579285906007988436431581652728403278976458865303760303301979673720,302264220284781517201020026,18662085000253069805333309088339067,2099763938661282206735015777408,2228552017807249618943145874561,31288416254140858668162,35049241881443712377145271124759683,493671858133208324219337674613453370904007656660679965088390714504,2228552016921805903403476587658,170161387176995477069626962895728022670,295005647204103770776638609,74445774203715786664649797383481398419,36749301299813494133909,257528356446190115056555162,3723878398533872664338930373788,34805427028982903952681496392340637,67797524626382444011397843746247808159,3367337155682124784364033807521,2505882025615091074130676815011,27585225986602111447124855753577637,34387757689040325973158,149555675508627120747522684244203803817,256314707251099346485908650,270830671523630291931272363,33060384707474399073452,13630789516704225927292148277974190,2505894110002662237794240566447,2535573237250959996159244407984,4090301392622498481252409873585,10385831803404314033131170755810495,411053226980487224038823106,34156845574283226654767691946824911,2535534551182010454859166815442,37634835091749663347926,251485055405562098671293656,299847400960540079474611423,3050430544645670673623737472231,5709682301696517132684382637595283649372755181,3050406367162404153155515978990,33945143977044304172277,2307798318193863359834839323901,680645826161727554313344410589044968658174,281713661888798176281105664,37783417916627104863489,37783417958408547636482,31436639006588096058629,2188930684470669074485440943367,309522645467177113512547592,19960278086147424687330798748308745,442483380261466868974720266,459410703171512495842432267,372357417537512892522468620,276872497851709278186280206,309522645521233511772427535,459410703171527889005483282,308311652477198167364375829,20771653702080126085675614175761690,454574999820965605759784219,251485055405562098671162652,1267801730861713414372449490205,3050430545678742395942117086494,20203587744205210467511671060600095,3367348035571725408464978875680,23122858178429835316226752189699361,10304612958345950833597208045688098,10385792154261403704605976006792483,23041778053986333224013949181924644,23041778062452503310179474363815205,1393966070788699087696407362395447527478566,10385792185695245956060604315505960,34156845569442210263649387090318633,10142205168611741242949953351456042,19960169089388443691848181800867115,84415795567515960144007297550290392364,85080896432395979681468193672747455789,85080734143368688774363780433075672366,85080734083947566003203784101304636719,277154422972770233947747054236986676528,85080734083962073113039159651401110833,70456386216586847059251190246918001970,83085512351595613066579389929799947571,696981374102595161235098419262841076454714,9317956058758073430759218042018397655946250032988809205057,84416119897857997621231704809455359299,5787265939829797048777835585733730018931986986795069674821,309522350283243140362933574,2535607095586705494857716995399,28485195987986680091979,82218076222091950461207979783410069788732526171478,51427534977983218819841782898751680947094047134207379057153520,51427534977983218819841782898508242514248655673909016076752372,153541493375647840120132864950697235957,76006560420846149990892802952962258230037730563579,1897367390392499566572927132547732376473674956942006226610252714717025791743628799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2470445082388638002798466310719350392164968514439102158506052150340356269896790237292141832864953532882854015494809371890327319140887360635287802585217096586151428955945961262024846719519859173290938548104442939023563546252985958682848449386734038075346699081413731452665764456813878512356624971461334225083893249677174961437695269679795978521277685702696992009084916955915709720491301044689288548841200622964699460185100367044689275873872629366688246357148101451941658102698187852096809353831264113953929859575076590746099598964015822604408528747212430198830967472426178537317748868357168665962894319378722092193269884401746455927005510520620314277451085531153211284032001689047707538701154479964135839472778017540162079414937786718696488499244157375213990373186142584897310920870463023430677536867192528898567085825485199199327227482995387158342256567769487492134883113489646453616196875631114209819054738970750290981692805748071137229360299030452057357323219795612193302816648135259820865208015596004791788734652991090085759457467582804871268979012880481431197274149461323811906894375486844123170003581441026755528966884923597297235463300587667412887743892924409930039455154976340142470616579588809718870935190652920443781663840282019321749388444487319024538725096736468481466912463308559324027915889516871068546020514636522836407612451096775400538142492701673332207550710820030704229002217943893551655621011700100323288311259989943025909245224061647893612126457996546075652980613055277668844371023711956253877402564427616420885810922174562768987159152125023117414297066793579727733623069681780401688121022640202878943643469997000185180734045113669436088034748980638505919001523661955556265707029888107688591545275807884158827759456695286754264682680709271950981420923347793529161600595381315779801518574764790601472612771837883102251610506874867289665508103636420610661688538741096438140345438667965071967168229046178001785231239080426084781685597395283119160351780216646555178979179140938691809135131989332718170957459746121754656948482803813987558973996209524401091743699916750821341793020343923500939263533498707837088872114620279584604524987618451792147361407933359092253902456023759027211335690785994135947072648124019522953941686361089664614889515288301139095675274456123738501888138588294043886059873337477951291956838721622717858010818083216341522393938350781172159635963351461582263608041476532571582178160720191613858505458792018580792018417792411788838276214127913219787127635340058630900488715577590718322812219687544205653210975595736298011626978901668862810426887961994371960985078062685031228107525745854913438107787588361014294655112339532499803371044789041932975837826866401830852428462512553153673957634280057817428583551794020843482025355024514494832535770823661623046221050550066563860412834572022536584174790711335198125628415789400337263265228248668001670734596513025706601306958852915522290791574796438215811237103095367277133536934880245894224807156139563901099488247955623084097131649850112211944000276908223783878242978907863034053431809481975060803209523363361198835211769749562964738830695364997159742371328467895790334473165240233764529581472812810560737645723679032102741826732457003422735219620249684854430754718971091424752915207994706606839836193530091583372682437874747803806661454081879113970011098249315502463458216239675227624492548396648763225941014984516759352196271324311614951448936503647956310264386227700081041650893704410719876291451361979439385342)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2268180609716298287802381243957,766329988509144741063660681373062707817072360294192694,1267796893830737750308275656247,372367009952535204732900923,4090296559280673508740310439484,309521760131528175302448702,308304569071606643158718016,37340209683300512241229,2535609513438380704520614155854,308309291618191715114620497,299849023337186274900973138,103776518815936970660737555431400543907329833080405,30911541116865416832086569659438678,23041778062448813961316353404704343,309522645611292308568741464,696981374102545613409348063619647491839579,309522350535486500937537117,309522350535400734466938462,2436525943521749829174854391391,276871169560024181851690592,3367308141019678070733075486311,19554590263066253201888247389886057,2386996251363792715008245798506,11419337375486687477512401919047351423740778101,2535592580064181927614629779065,2535609513438380717723344639610,2535592584787088904016773518971,1053714924651991962367140609291533174364189976364357246,304684285785520993186748031,2535602259293131206179828700800,301050276284162521898817153,1393966071762502398335646880875913449576073,85080734143383198392956350007671035530,10304702135967960400221123665073804,151133585647605209121986189,696981374102783328121069364666285225809551,2535534551182082527852274128528,2535609505025620492630135150225,309521760167611957567559315,309522645521213707139389076,309522350535468914121021078,3763492480380958365525756188311,3763488853161210035821708482200,20040902579736923990031048924272281,309522350535444721643165338,309522350535468915193943707,2535534551182082523448321283744,2535602259293131190792571590305,2535592584786602453677386995362,165507790830266260795410344107178202790,28558900518836120726630940724336296,1344956105193903735217760836003125836125865,3367314186239072009213235205802,309521759915375181712627372,301050571432061099081242285,3723878398533872686337485444784,33183686005751530602567561067566779,3119711666549271614484414109372,295010370147117773816501961,2535602256193555731454431827667,128627310138254399668458335252754284172585120601813,2080014525801965701904715870424972638721752,18986593655225557055714709187335907,233349692191672781339006694,1257864358263297914518566246122,1911606725719918937649300936427,1393966072005812075745988682466636766385905,2535573237251032053753551034204,20365847024664450276893813787334542,2822606057120726298712267986831,696982703330798934589404045295049543489424,2436495720228649482054496196509,284124281611710407660214175,914746799889189085788320324952079732971424,82962296248093389269110221913610940604064520713942219389802402,3892286588954501474704605452195,4040839403409636916887861598117,3921997159638240410497545672614,4050742913983030149891693352871,3931900670211633643501377427368,914749458669699214114196137807873013061545,33183686025096262285889276093863850,18243686595566799798841288312948624033281415084,914749459643373729428114477731924622383021,914746799808108972233562450759506815227822,4044268465329162778326707144795460484149817954741842637284587889366959,7493731023891333137299940461641261956857010096,149088332429243204588492250869879925261754891376561,28558900526089675608294316799989683,7493741914255329007830958923515170754182453173,56377825827973983311798,183777976978065778931406782,299840317266700586930935744,218841106670827722264287171,305886717522460378378934212,93547390251282746509616626770196922970362319116229,3367337155829698736953710188487,3050387024349344368883466541000,33102090922442304257551995165153225,658851137381501042017714165458304762812371,271840755917627272618200858013544421334,271840755442217187708635586353485256664,5709682301696517112872505862614483629014390746,10385851610443909113157687534589915,3723877189608089100496201881564,297429254335577019732662237,61387797081285308731947167334554030711014900832222,164844068971187020420266974388265162719,664292329748109851069134687919590429300704,411052931922660649335396321,664292329748109851069134687923989281118178,111663265045577650314176588846922340324,4040782583748739252703300098022,3367314185206000234111855007719,28558900518836120564490359022721001,32210130306090624194549959415240683,309522645737393088470423532,307607415238856311677320831851106488802559155741318902447072289667455239002106,27156904261108635736060,18243686595565582448212272960703207926042662910,20643184194655935681966814330240376922276091329156418219859988330501797583436898310143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1078509312375577808138637066328821348451232421204303624488333803912332129486437585929392831461170233126926276077221436960225256630645104560825378733054147805582458287826153308061390055484245183172351658244384159639883969440590421519018527853533207730124449687855795239872801108484468965720119368985576648567535820923222396639602027894534242898159843707588738950803814337163747186965477023665253877520753439481907146437526446679018452584300929004893527971055939833298634004432438453867249603547785336491484337225014539225897260317079702275025534977413091318706105547598841005216100196478811099194641558138233774298796128597097835252586855894131234441973731142120687473241452228561719946937601224960551374315882075883976200529955694619514954391935867501785318330355450278927449405733544060560555956991692744251783688647313318650413912079346980088171384777529048575348347464358723111034036484798161399308504710549613984800310128521493899175870732517749826446459818267391664404816711565777993826439131916595573305382552977532726384972310402030522281647473950497314179451198173465737621385062919284315990246068649332601796332238527419156288671397647587409532606870534745729746029338145871824430353351183454099650003716241320479716509519635175396909953305162702602757254778606258033676321659551241804487066651496405745210242116448076990092489739597349445518931554585962911463665771918183383461638320413853347235978078324793019784673694626192873759121230661461194812644442977756068849797418499213044434113444407456283257144863901953385082241441577281741474796837742777582391028508030977629579575596097042172440959610739068247445453601201843023245947266803946004644467467643783893076977729694660100087979858536584787724891080237665793721919095644020397770508349867976358021279739599896612032286247919063402720052249847430095014722253496899222078184823879183180875663790705752271434672201885436162834384376104542135141712835246081090104976411949836710239493403049866550313166362345915498530294931078586212864407118338303231210364500832186884131615664374050429304456480917448090134043192679867876257648741073152856104106014866412899215615169343451102750277193819212794995319761839623847116402164933895477816954208269017742745121899779708595705009244408071480779005693908684484838697030520114163469228115043243306433564729679114967485325224676625008204605233463392741385963985633232648400060273227586021203682699152271357565938561314618207074215375894660981947056272803529336529023020755637649897672320219883594764322999541356481698583970082197546920636544288173564871983662298817801608130495117989146084529254349913874326227226497685703729079043211160855462655637598875216938197795364521959175960770490720567436493870624610541752017760136157454596398365676362386474964824942006208628754763708571533957820259553972746893399924827751710848649644975505770356082317351765252066695231007713773353756068654641938458696309916555341029054226569014198769362267965098219871354273039127614056217857670901079290075242041221602448115689417796617901935775330884373409200820235163549181293834358632071103138114940790061939546723201611410216488543405646239816855208108329363283058451162038573438313274900476629250934620179680178669406042963204611720751239312331591853447813852129379690050912065986752377366709879818480832426524456556375092848452733563421142231542332249123180669158455278362356647828018289)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522350427382523064326145,309522645611279106643564546,1851221156783989188807646457891859437590533,10385831803401509659648809564411913,3763492480381300654490329716746,4119731183408978697476921465425299501209169945708818798621,252580904543996712395385896879654737953,1393966071681323180664251965608642059966503,3763488853161210035821440047144,3931900673015845035858402089003,7552640922260075153513903722148384711084315606408388352073,299840169602647393511413835,1034570063735885040519894489866705799747664,475120244689819433395427409,2535573237251068093547833956450,68302419521928249811921694091566620708886461621737137882994787,70709393678579713102296774985930329185429363935642438273734773,30830530399284500387288126004828282,156867727846897155285295531647311288443,36749301304219057395836,36749301304219057395837,15416453767772203485967539201742977,478748793378398744574007426,2307781390870665064049204205699,301050276284162521898293380,297422908529473087269968005,85080734143368687593267697174912047248,85080734143368687593267697176254224529,2228535091960331296396007839897,291384330431837069465753754,2069085621009909318230795267792193962547355,4107678717906163869,309521760167611957566511262,170161387127454900003960326243988281505,204718312676478827893492979559597643943,3783299521305122723869572929708,502895776268746819076542077066179230188908804988672190,7552640921163235192771705385036427759156296479943573051585,257528356446190115055900866,297423793973223808626890947,51428246055912718956786701605232982197715166683523104362993874,9342595713991433340076454591501343916881284408352088201427,1339504275108472125648408396882977426872532,626970984515112102025760689848144575499168835164167228663028455639,37783526016212301486462,93546498188828968466839023508232643748277697911167,2535602251027890870691969636738,2535534551181992440460657596803,93181702658770405382848624351819680917133873486212,170161387127405333307216085940023073157,421296576079443398373066242882909134384867593764725870219829877137,164179212059802700133947472185606281618,307100217017585012958992787,11419370053895838475746108243568406258376776097,2535592584787088897419703753122,2535573237251068084749593450915,84045845298562189888819130682570909738448865991078,26616315499612360559334464943866662780854067387431763367481265202164963766,93546855033417257203232485104320643388398434458040,421296576079443398373066237435067463463896117645682050273417009599,8544974929684941498842097316505859532201519601868375065640210963222044627085669539990465958582772,2357027843860584231711013109460853557253164380321868920240349176906354645475965870236108103803381320772468130273638440377525024791039]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 300825682897474353059673180585845828637518962386893205441098048302506713317285833635702482935402734101561940301491324527704015566681371526204717125300619345844322064688649101929231510809749754642697884876653962813622994780027751956100577583375556047129334150480005620406224429871521630737844600272879916322577447659945360297025082089514235545187029099722753847210734385691576685266628624225818846595023001503135792089634187150936441033626327204469982793224295213999486964125775212368269554577690478984687431480863932182925616535192147982422185631240672416328895644216360969350896437680871282391228872627158487317253869744706648127076274052775523054695336172904085712243655470665802737734659698988176773370551673891042464041775603951426678535661088853689497354122913100095884298371121792098498224155230216701684551243606708067196487164997803504743929258670137230284405675725606652365535395659025125532834557375453468490465604593295389226484567066281463485949765151345195521191638321833917308896387349072622414850360386369020446423327725522554842716089489888539874727359378579951252052219438045522566376849631993240638590787979142346065700163207061409766648832270175068819239748123141541261234908042100397893163947110674525171493466083606605639867564918614746253849227168184917240344462055491697804418379348346672147453089593472281135297479467693794951413313075508455374225453438618117110064108492420855921673309463633936657700877636317887583096755666554829117878974422961040501667319401146835248888944005232811496376195796288985893252810630972030530378561106636427497107661655521937116745459165599084803829986341668269368908253947290931331651102299791293465425771207751325238442247524460369659634251122616218025963747459222824600157856610284537782307228164441198408823180072786846735153602797244531141973268561581977848308526651644671601646482538377491174628512235358957137231053967242666444805892304524207224314436344257601052201061162784554628767773844053672316537208566703814732875750475581318263833598785638977138353024226099943572778833174149301160705443301961502245784382354710679700355554540596863247223628036696471015670263460330882756834429576573934949133338538116227190174257961935285127634678910620625191237935512685299548234992424231096612700614579730640777140693777689377258663452453416962176683442328066159579774286375007973245496709211716370759385744471109008947221214479775172554233273531368444659577385584010052803372940580317450244278751503983073165916123088174065529646796091668916736225723157186573402927368730458995283689732737766279310721646189823021143819936174181367752613649616777688683382656493415488179698208495410283434666080230263639932224959247482318962142862212286941440656207678251868851611882320130895499975955696717320550444878672379048723507163842146040944007007388631516625018080300224612324801194726380373971244728289275240611457247733933465779667592297567242515825334663046442035248318010826044236744887145778107781644526674595997510954917337898442285776116647513564235231129601356735936377397625715844567926286)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233350430385732287898360404,2535602251470738844647759026773,766334007638658292076918291850356515103849944324151920,155536227617059017223513458184738314865,459410260377588336681720434,147559967434218918583569497410671745653,309522645611336289839159926,28485105777428551965307,2535609512109836822241314642559,309522645521220304209156736,921953237446683983492639817489986156980167635290495618,93547390278505335863291703847266891564903776033411,28485069849815329577604,27451998048305802025605,259946208121448173377919622,309521760167592156693437063,170161874024146981902586506889259129480,2535592584786602458078922709641,454574852247034997724977802,309513494891216874286914188,2812717047605735539791866272397,1257893374253856096694876150414,1881891329073755308344841181839,1393966071032206845183851085921427375004304,10304662521891426120934952484346513,10385831759876785952599403114961554,253908023169185266345754480522927446675,1393962081968589779969775624883709890108052,128627310138182612593645093906624390137673543359125,20771653702081896955120888212363926,9817646992405739255553899744893592,27585344862694772468870785960680090,4119731184140978553880787581943081084145767445814319454876,76534544008192395266816490459978585876363383144698889441057437,170161387157184809810473328887175846563,11419370058548542544940280217746088318601534230,2535592580064145890018564512574,2535592580064181927614629714751,10884026937243897532069148304969246812118620997,3763492480381300689674701806407,9342595713624987364295135128791585243867780442920795183953,303476687338749369458039634,307100217990371337154730917,170161873865671311404612835625621789628,51426750325299057082981605616992772762154147033860270638144451,4468072241212070853,2476177510334555939558418127814,3451291181372653761092152100750525817499752353157328710879971157908459,307103760846097399959526381,299846662153944840078629870,37488252021224001936368,11419370053895919506345692487112871012262484980,766340951867972448555622286131743944363943616738237430,87700669805878246471581827732919017896147919215615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15115549690927062402556479213297228108967550837934394817872711437506573826034059246872447451857393668599927625912894637397646098671311746119647225031527629276060620759574701235289243371830735304833467695341398677950516620566995948306027011163162229004889810758607523028778009206007193888705409263205572615681058883315405650418971484728187234112544094613945715802387223505230453941489855332058001823522808647501494834380766939348006172352146893194335192344709023088945522759699386996313578506655368174135429604543086357073492715873957496698285161341476193583567175180189490813985477678492069629837491245019214073957782292108209339040405436513428295724198361879538838262367359919044813221530345217316396744725077460138285726176364347496443067837591253290672639898692871926596887613552011000532671632230026779234006004438496662226349714435081312565511344952613378902973752846346348721111480186417118619834165998373517872259705791884867909272604894347849651723521573719673385208359573857501799193808554859244461425383601373950669058441068054694706512945114332748160773543357400941032054122254408199300206931541034109574022577791605964313481479541378013685859659383776892978667545267307743506444006268655737645642258841725403860474323180435143243727741021734110654059162731197689577062147973962696514893432136899351881260932656522080306010844570731506088703582385557695362910667159280486800878129610695811969046117481481580483292599412499014739579350941966179605156507923464031322068548275482709325864771203966177220266651963388619836859466393086306211245459860730455498936818694796817145234809627430250695188192357848379110814923308906543135210803404731093821015146970880935514397275586757080953653230988169661111074861644674957195069971947002610654306623240189832363340082716827703412171290810019797861319529231918690745438055298065809850940749301177716076463221149979695224069641734347101637676293216777934465003318586027277128692032916277393262386086827282245704189586906390154853577704746425449704772414569349982134958268961371180013883595431289023152681876843824756941507781024977688178325710539857777796398195080824583833283427792167414693363361671676070842535255456272314278576182226361160300252077364033624331648826495523994751182078157515767424220240081224918656869223202708520716103857347714621903996605375055587618714314325657007248897054236450951806770008990512918067893874433422736260576322318697921302903237099462117279044976177432220273757465880584886098350605366867157478606268087735795593256941629204568067585930059168500234963606869947451748955597461293030097223209640891260822891313338783267621495919631222284615989105443627324534316734990865808185834649869405776888378229186284124722709832535393581172645168168333362818024203164149122307283205510188782811807546049991626816606277248520686721880630727811730868880206011091201921273061026576441652041374599006775447853086519329733869095587070297240696322959714608854904791980883674372874227237102800574883084486663827684017787374361365609584674985846083535043719482697780039249539098257546888166763498150306788973328696820631203221124)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [301051014171944261736045619,93544713900517412335796699365504709578662895066167,309522350535431527503633464,309522350427358332196887610,3109852884902137712962876283963,20771653644047259471552534679919677,20771653687570064482984909050485824,22717259503954093552173531802115138,299846663072683562106494020,299846662856510779992316998,25477222246514202538200337923611720,1393962083347793628182385701033436276595790,34978125583383227964542,1990845768713845480738013846655,252573441568004149662038090118461299843,36602375751213969742984,2971186666981141018193452113033,10884026937243897532080031589239174628882160780,421300393734270055367624244296439912243713642969915883247253757108,259947093583189105867463879,199397830573228532811082386717214153971,162184396411408589521477348556355542331,309521760131525973862292799,2069085621009077348776968584234575009324353,3367308141019678094922330578244,299841055262535713952668999,2515764992124387316982068026696,210374344090879685070069065,275656339322847180016229706,81756933848534357692519516704634182993,15416473547005324375427447540620630,27451998048305802550617,7493540445160713799436724301084631473301101915,1238062155109366094078000536931,165507384894864844945265952432606911870,2535592580064181918811824889216,6081663742834792638150054694762329652501588412761271180698,51427510458053834214801379060468484908196171646465285699837434,6277865078067270490020272521143248307196445448847181159935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 113136864053750535517160797286835596291884247698411271916725893879468165872163952834417443199729539488928566295714061840231583888889449748368900438713324565786858108176966940078128542212576475639334778493182630699571011244663365631692514024526197667762157482089072312968545182627074196695158718090793312428660693030666249356426381344446708744230332902110700878941287918735215320909753933299516583275892969708851963193149493579758160368945960532088787538244003946648804112025774124259681611947342605715979969088263728163275011277770501762300204074422995154589531223419229939610629566606954260799367204728852259928004837126479811741363440879932605638120225293979568681802782057157147381633579868203078145615965636472115665641345040621507164198555563759594957963375528894891781533176053502691038561440527895043624141942139653254068528469546602264968524697695432860704070807514235924587028262019313041267564022177428834316813793692841967046976170106796778303517507668401030840775430650704385647452014165291943883787581149625661578993863790628648257192690542672374139320616258277064811874681555537439391959491028150925790391577812943764926499941532072492325147437560767106216068340475851323386866602111695476435410130492080239456921505042094821590750249986002018466400044547743051990145888473732478718102023110352808831718859421262936331655673970959691711619662212290709268630006812628474770471564351505274622661594959681289740185999699067036770479573251215828700884852584074044703129436921818617989052647816455126624205378944565320024177879710821568963006954658993820153924777887201089362084090045244822131663734411968247926416746703295339350229987214580378779125557752973612647117317780154463585362723959089187900612544781407898952747880771790082970627106298165944680805466055476314182849708355889267515180984608449989311480659525622250781920664351161099556528120566529967171149931810052947832431889269777045724431063285319539437189206335801906694697120221791181186877328472113363854474765572012743825852651546283434442665042378253946963937159658593947432422420289121146518107512634087864995154280690810748221420854454298776754456060049157671168323588664991818635976040841429824012755348240655037040175805171532542081903734152854461893512563449752624063560504815983341205851523450338301718626087693227817798772347190730226379452482767693916294486900579480353223756986364972705694513800597862162126667507629296607279661183666002083765202148889694909093199493525209224454169090407566062726621031285806375338286113566872921242851884756194196132790902802136909642533067364163833040879049039764028971171386913612618988132588626809628167239747575797595545948209033137694777507467217122860519241422425487237179322688808371429149818032756757843868596356030129934134588797366962485652633447307946492780670304520246590760064826993164275374990021154139345265249095379727885504784270427937279035258141080059287454299429165235764864846488309139063342704161166482085051147953485064400799284089633259322226097265668615611736284380017783536287134871431714164432858893)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93547479481507398039365020717287425606234222829057,2535592584786602444881293975046,25070019022813980751505098938031625,2535534550296548722723575602698,309522645683363088960822796,188755243744327666796628100949362482701,170161874024088945641483228468768185875,84415389364680805607074517873792261673,162183016791570212783332261956053376556,61149518437970387446862592061469236781,93544713900517412335747170883157403223754632240765,270830672514492581113634431,3819448341754453633,309522350535479910310223490,549936186327894802680859423265760572120709,25475964284228668315058909844971142,252573928345834637301749856926650244743,1393964741803785193176214350598428331089548,1677052415984866083584231499855657979256461,309522350373323932762283663,37191986864873718849169,297423793991242609478180499,20771574415885778351016849696005819,766340949771435613865779838589938240615406614858342092,85080734143383199721626390246577938126,696981374102832860234769138515367879941840,299844891680778949317238481,20447125224344775625452546622496471,23285474029140240721545706242744027,19960278077684647973476277436030684,308304569089632041884655325,2535602259293077156387230490334,309522645737386494085799647,1393966071032157365060455962405020397477614,30992789678531565876401078630063857,4103816290599479792122311665905450514641460981,309521760167556972321349369,37783417923224175550203,259947536305046874896703228,664311603554048732349734839238906694377213,1257893368645937763517066944254,309522350283232149005573887,279290349400862145136533249,11419293798740119705718241772284043014897409800,276470479753075885504558902377892610177465428237428559450629938976,20771574454571847336571547723538209,27585225986601521151314490605477666,2535592580064145890014805925668,1355848463355920025909220346250006740279078,766340952447552261608279695165755379734471137762910001,85080734083962077540257695559714479924,1267801728500530170732697526070,128620753207340805412839218417745091397708449587004,309521760077513567076327230,33832327020622881016240913838120769,2535592580064181927607917911874,19960000754931576289883107172818758,85080734143383199721572292067951681351,379621450331966111025307467,421299990822787448727401802216138783579568235147931059687544233936,3109858921119466405711731138513,3109858920971676286937010708435,93544713900517412335747170883157403195167329918932,277154422952923298767151708064971562967,10385831774383895787981550281203673,3050435389646270299072333750234,369446644588512,309522350535433719815774177,2228549600398350246456756674530,218840368746951182229184483,19148456740462296943034234454679524,30107896884559181422565,275659882268902548737269734,34535655960183509000167,23024130987472599818216,19148337890964675408824519141629929,218840368747017152926851050,291379607488893422549606379,291386101247210526577270764,291386101787642481861730285,93547390278505335863291703846528012846105281601518,203120938458705876172939247,111663427720848277073769570917001863152,4040839402819269048934044278769,3882383077790740373746956378098,3931900679362155584742921347059,3852672516847891247149377396724,4011128841876419922336465297397,494475453367069110094143478,479968343531693559997669367,166172810664572085596493051637617926136,275659880251032605258063865,914749458669699176637495729778561074503674,111663752397872769705580380582510338043,914762087877360002111809138383943109976060,170156843342767539266461829307968004093,4050742920623966138008735490046,13630769658883990516867259380670463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 14030515799751801604547026415548667207029689622511926929914515085303783709170459797017411648004362851634924158136744881092682538325820691164224173222105272989828685441757930320719311299134185217331477241836372161404585274060150103890714487485437907735461938303675688236209609068195189624092003289619711742832475976573652114517790793457407510806665164462746909997181216445866384426047851853365275928526487668827093491459904855348605934019262668229368203363810176096892376720213806362195002028284524552307873566661649974097989280809240281469016294160657524361346356531368829445942377821221293150813547030114804837515999573640960617942046387443929362353364652581871021045450485902027339726727359966501955579428798216053812336067023396825702583346705613814398773858626961338441474591342586639871003384886788225861735481273520184513506156220977666261548517800280608786806108977203809072216883672115376791175099958096507205951226787756572388627510240274828301274904890207294013126229750810563116273616262484493007917316453115306733688170241221837510683189311076982603952020408569452205186363946951244932820276849358941908045250731665719704996799748023901549772164929889987461098319491476396317494127493199448716219398635971186494483447339097934525514651233061475834888957167036499567616361150894673255497099671593916128233658737892667151308449140171856145315712963469866738924121452381628670278481721431563439172045132776969684726675979432523300307530894133530977764052110805207287954871787086655354210866110127280143552358258579049428021499607191165478707951528230753009257981468299942590325974986265742616077846352841401722234919320123342384885654384413322940297836701910489233443301899337103611885530932312765109853912850638475083232447253138993947852504506541965199581160391663969519588053461074607120976184461149682789501606821887545522853126878390212080487876114165480613727169485540436166543641714403786675645385938314304685547091334215358490832591856875767153784170503030172408785076441245280882254774663120222535817391858643974916441833238531023384130075490398334753713998698181996432769152552294629901053936893751345279750217762323590360143457125305485859476179692888091353641500104681780577544826100717712930524720562731237229262416720988261740399042854942613604912677227209707011466147805057545187413411854223413972395609507315422696789173359245706840463943187562212792861587235214763612228907249680472209098613091212166614349984234207473494942094069244247197148388125399218350975334287832434116611123750327593732198307614062632836099776897333428441058681422645597954801149269409882379146911849525001872790458076657885027866590289548971891392061225363378308905601874003567206787504002540969658144892909594727425897036165170356183306664531535782081585826735928184678030170341992015728893448249923540344510587590020700052554157458787814684896264287728040108004490032658722722077328111219488381358214671315935288016855741867235337860288512231116093664152032793858042914096980873671734752887850775808315751895101175264705503714576354401275199313830697388257357484918204973618336797620664207780932617695364535395657147763458348954260255202927311306350700943361418727177283828858557488315426192901389418326629127927034712878483152)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2227012523872751763697787226648340811292672,3931900672130203148748774350849,18580598803670650117329899989770242,479968343874004520978751491,170160737614933877809324730900802707460,170160737614936296251548018486195527685,1393956762541558138892534027946184601247753,304684285785520993182588939,2535592584786602442682270523407,272039746142370141999669265,13630888574881387629948059094622228,13630789516704225927292148277977109,1236234549404582221345755784416357625922615209720160279,473923715550627485418004505,479968344648700631291535386,470296938091783597893885979,489639751205617664689184796,493266528736527943417995293,478759418901152393321521182,111663752278976117483106659851211022367,13630829150130953333196330930282528,13630789515496923997629956281737250,111663427859507233471161426821830025258,13738173804382741205284590113487606550021054508,111665456209411159274407334344532434990,4040839405623516472290869256241,4119731184140978537567837571590087963604757648789274763317,64475022336393367392896024818330771513,85080896363045947382709650666074054716,297424236713100378507419709,28272963879487196122582315942244096910792455756404814876927070893641736264,2535609512109944928430023745609,170161387127416214229888441160540889162,37783526058001260552268,1897361963853091311113434646499645869626840370269565510585933627271949764940177490,766338392143570284785672853376372316952948331429240931,252571818598902085585108033260087582821,111663427859507233471161426821831106664,309522350427393520863944809,9456550544876247924397865111821486896613859435,3367323858974046723131675648110,25477222159454571458507925149884527,2426653862804904212194223464563,4576211425201856630,170161387127454904431178875342951817340,11240936858418666293953748052032969633069506686,37783454024602115383427,143572851384055723412567124454508994694,170161387127416214230014561741316563089,1393956762541459079506446559727652875542674,309520579431856258723258516,105021344610109529284384611768929820821,28272154980699751883638554684200944693075893572405904581848795658236600474,2387027691404276312182170591393,34093060229597429735586,37783489987423336538275,379611415068972046080712870,309522350535453520957972647,10304612958345951031786379854618795,67130557571836499440585700758889472172,139215524556115988646942017739525147327510065488047,1393962083753352669225348157814283902820532,93547211562161028175344414271512174780365220520125,20771574415885778351016849696071886,231605493601892367430767039972974272757380142287326582008766685643419935350993,10304662521891426229021343541240020,500936855043853420011245967674161800814806,93547211562161029392378130639611159832523335934167,34387865828215995048152,309521759789248006552527066,7870416797987819178001300456382683,170161386622325797869040726342818668768,20771713137714434443760168842043620,691536855745082318962511251065841807663341,170156843342766330045494309499440472302,128285918037106216363040850162427175152,1393956765706000319089577135077272340144373,13630789516704225927270155629502711,111663427720855531219505499799254343929,3783299521305122719464814518523,309522645683327904588472572,64474454428924465145944010310200107262,170161387176930189171688992230809018625,188757596781148724917920911364494762252,696981374102476288765967490703535460884749,36602375933722696130831,33059303885329165885715,252573928385564775880719306025218253076,18499657307960841639601579058700566,20771574415885483113035278138188057,19311171596153290128352622249681180,309521760077517965122773278,309521760077478384851755296,30107896884560523600161,20771574415885483113035278138188066,280504588423245939216589092,33945864616756353704231,2416724952392762755712671162667,20041199720407857851505855511666993,309520579377813059704201523,276870726603950640061489461,36750364191111018455352,36454369571818324631866,305893801954967172131594559,309521760077504773130821952,23041778044314926414897535674622273,34536232493505190306116,218840368746979769531507015,20771693319792293485995137892098379,20771653705711035615192017739718993,309522350283216752083870034,291386101481397707200536916,20771713114738202863038706224472405,305895277352188710889988439,170161711675732423608714572436237197657,301058098604442265301819739,5174301065441922004403806398920305781714231644,170161387157184810844229622547298394462,309522645683385090199986528,2505873561363520493802665288033,20771693319790522598564061775143269,6896603640647778808313998771921256,282921554762881441159455081,2505873561068372577628196184426,745384844730339966626131676129392414696367711120171372,301056475002731203686310257,7493709247814422516140682236556082027139703154,71783180135056067456534819369097535860,939912169655305636888321199338745017935568383753986422,502896873064084296128025649610544574934000722420310392,696981374102783342633197795423546388783481,253228319048638126180440218127293555070,10750244246118282175332814375716670334011974023,162185370066125327062785783724791570827,36749301304219056873868,28558900489821458297999870747517325,301056475002632243613278606,20771653702079831099933015883915666,20771653702081897495618814194491799,217631441774221533327303064,307100218566832089459204506,19554471391804572695708851207872928,20771693316163154627787610966466979,2535592584787124941607737532836,291386101679666075253612966,10527149665894360944619353851074914579057615274,20771099040865030288909260555559339,2080058390325826637983610346104367606571436,4787213231199713579520076787786167,28558900526093807769041019041915320,5709682307680071384387426043014821700629569981,85080734143383199721572292067683246526,301056475146855187855188415,170161873994423121152534274659233046976,142243623358560248810873879190975029697,278086146560290300984828354,1143446733721359471018352539157499779775219393219928533,2693845784153945568554172948951,502896873064084296130216545992181108421783234670764515,2832481768008691151386056270309,27009258270715322573287,7493731031867512596583440722356800852923261417,23042055352555132662802367977923050,83083646369913287366921568327295607278,23042055352555133149195526585754096,309522350517445710927602161,20771653702081897135264873307185656,17282524589036943210197275907465725,19135520330411050811632432042751357427602989567]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4473185535691983414003655416996081499149296768984023398339085287981585353682014640351707625694463637401592792934406768250683077719635386465497579219673546153080583051661268233548747600134027568396579284551758412752031755111309778699098570871214217997725680352485821283124660229546593987950929299026705905714910581893197270849068113520502043931304645695070278271046609874035104463305895702582392273075919157283092857088909829446489694348426380121756054697569567746167705607085516366460395322227534316641668735008882223330592694162243443616975967339333941312608868648981442303758050363891019277608434065693917850824792666286150911204242651454672849560171413792573485805999893927356352428129884969712571333658023649133048273299398138990489208427777712569204218869299324684580997455957874648960955986402193724818381213065489185827020582903476223568955977546998096342731190181810374553753008154235540131696019967315403593309142940192056076347941539618971534701134670601866930384311369039996538183384852889647374627781893439041054977768400206693401758647377859055201709454567771018776916799833143876795344508744408702218928419892317275113260551844762101406062354187029254924542815648366816069043362807593283300283167948777237684807203340886842889658472085223043445550260224969322413971786681793518326068364418009610459919948813451301353239545845816274780737887304012153425633023234501413139618139315388830496656119124470907874170831597728422024199556356769145980686069188511781623083086207355100141523283369459721927228228004207646259385778131184720966181555110447096409396903337933727585598323507456458913081353883534126355041796688976507103289058362518563000191713942127894353069432796149749028224203141393493672273427254321560706306016483054703262576006984869219063845317838776979393294436080612879065490339828929884660472960545007237125400032507856875028090958530899978242678341260742842011793519618843364883554613814764936601471439123718719911720680256696780364240999322913835318801378090149087432939555129076311502183698196674357262850029280553803034223872206951765191543262505604255370198527531567497409522805440388126638236680506432904409596893166296580490264879636685192166930488135229050065039286565143710580873668065763451111863969472636338799689234100248558150466037802309659865230217055075440049570273870015655011323094589800304693758077222839617934825251361874697081332951870810509001358087230575157426397591112902301376592840354391113249721864266432969364741708675740313645571118329595157104039553555869678521122519973503141801319056427318006505948446515274958938461839941913355522421573866264590500721845144204897984488564206131138514289914548597498098286078243326550295311862177078128260230444214644104930450398049148866814756929242409357448525869035671530549686058444870832643363549101582780196381246002278186012599238530489531103132698093575104735593319540549105171908978494008872812780983109449674589054631300845638114195623009789670546854982386770258754164108159224179161741705737462835129562055129043074925203362817058875813233085222548408244488030248998653163284398947864949051475199150205566866553161806695872440223982488723813770354925746269289019758973709158515308593187137550878015123334272383174369543526144123782378814614931551714675407236652350176863107682564506306461603850217270648578649121055241967550230087609737626905188624558482733050405016083617717661772200500027227539556995534640920655366983680097451225224029276952194622476645822221204092139812031167331314879554596746336884926295894552086832264819229170322392994167405532930533405589557985937670613129811222522)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4868362669401098509501331524854276,2109668667310980931622802825733,277157668168210337643746101874524070428,11107110615134766841710622758775601635567870499,10385831768342660890769587916546599,1012799968594455533824759821661946633953836,204719610572299531364437101500917490221,265995560126506518563168814,1393964077190173592419281090404802507317847,170161711576683920953522628248590361177,11419359166854344964544528916396011971167920738,766338758366386134382501032587099192770191981365961333,210377887631161691622089358,766338759660052608384263233187040004676651127684375259,309522645737428285728432867,20771693319792293269822355778314983,13630789516705997463318542455972584,20771653702080126247838195236741865,37340732067859855057642,20771653705711035777321604325057259,33059411727627567538938,20771693316162416307598729149686538,766340221518588974749603167383090837221547100374737694,51428123561043772608604024519944279777471211629486563482444676,625343160028281840785223337202510003490054745445609282706112160651,766338759660117942598712053372024972601278027180975037,167500902290728961166086688406147900352,1897367392822129947051501897937048483668000765140031760716213076702249233712554958,3451282952444384907481837605398048279795406594504333671144582854648798,766335834515704955705566115781032672751650593026515935,1043086765810537832972151135141639952959358557392167340766172504278044075738893157897299993578,1383075040069301590980433595491665644004333,51428123599943464492787790816696966210887342932578322168587250,231612230569107663368785751021297291072928585450247780234940682731924734518265,49418985091154458916322487244894237672895789692137504303260671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2574462302718381132175778908881030042168014143761463496278146938478285433021789659135645648330465371412321062334035902687899035393001744395862315121741266653270334566812939322121297298012840084716994310620561439042275776360590752007136080657360660573999215550604800491460084599542562738033223667426165224491149964936875578052833931546644428232791159695025142842822239032725698837334326892548549631191957809903795820366152951787219186452902140578812978785452686563500053339890164832062682576115272073368816225919120121440496138712608467969192810789210251091747384556022472262321781010376326554030698401814672744571880729581769808744646620139541539180497481491846871673486802021729314732176861035317811228384661176483710116835354326927452632839594947442724895087840895871627286794826540061343623676454340953703800733523147997506262133552579878299230287314750886757578360335717456329329207642848733475530893873497985515846605441858521629634173475937616423120868891789087120770542160041616440717093738883068701269192313725007299061573566030964324421096912579827175541889640911059257973906744591441728014168662894906252455137208999919428956277077405283368079492693862345912281421181700114742070815717547240004246009693115095468960641686993041917399423781795931095088198379792179138292482972117627034782953755325405909920847795909492886465297157531839594551601271676034275834475493267085322605239726150153182701454403757552108288488535578975771017770434073139607472656515178475818043013540649252536721452639485874401532128725009755541376432493634108630341793587318344115035312636961387879376564840821374348783051377421542658720163527224585901405259578820761846459093863074765810846294576479024748438437332044287907148730561611839696412910330560242067696818886147952836771018323587438377524713462131714807788555745725760254688437080797743032702117418867210175249198064012535020904042520923540884175953660664589405835898245744455366138677143595206763655533886153415625967414418434486527411700700716970866678208304985360983929227516623769431657690327495285310874091015010049263170130695836377516744786437145406187430919821964207404054848309546231125796541490692796043149871290602684452351328709049043425053641142695782701355220493637071374315511336965698306443007304183607457375577990330340710747263721042181359576397090474536823486575016510039798320872963688067168836540379807128847468156614181805630521909857159863392134676358427702037738920390881651525210078583025519109348959782638114546780785483837265392135573504506584140192734158220832562264503175489931857629808427019534453294716335257491782258773731190249103111096044160236999923655026037936266924864316618581262472753407553516272678793384281421522826574299302507421789863642592949758505864869221569022220737353087812642284278554299566031344546795883654077777366456858913139528723457928394295171623269092962330338235562057204335933139794886377971923915842871314868002383997458412412218792009969946510416230070747031840572484701552887089440)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2436528365948307702699026621657,93547211872543747618306571560782624442281232344449,28272802078663150356460045440485317937315990891721632840551969712962839942,3451269784993060346247564140684234935928181024080956168098431562982829,28272802078663150356460045440485323381833861894147821040074235193162769876,1043085770678271785024989884167857083665707933317127111105442580312655010132683001634262656511]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 13987979452698002410913847730080696551968075828836983526554602148829537755490267082591952162309224550666501681849494462046335981293886965452006379480504946008886456196890388662441783831984864001461171298303247093680313510389003954856692290467644854209381899292000724630698913782537066063760749371070635637064787519536822032900809353419691940655598979480643337105686909978534619894878456134960432412012907866267369986686237352127583650004583548041853594849261630707063137296653714791352642747984328878262589679558958484873835237759047717293918493496060696627628334042511204922337737572150452207566147624772038372384873517868268719121033431694519159838976542333253710318995950082200800402718455507982879853733803004557609973484140681127771159807361504807985555018639307716667301216150322389736248178418944063638261734640230985749912645383735086960704796977508003924387043868897090210880603484736466347671265233632434686534215076286017150899077406847030378380597409634682666084546038359046960882721405108284645965437901949777390293064067860865712552367666968187196007841754748795941424002956352000884578648735756690673035636067412340433720573602108630844117911381439367616396542763178212876587287710225434109219688791112034354367455023513500470293689713128486923590636703045413816281576669166087452301349887614734532696365261329934166945370146698180714993490804478174425506914702637253050977031871262173905858832811596203328342028202850017439678466743590971117211235339088705447818032016780310160329506713337647215071742370325684975361826362665548405259514968005942378960464958056113449192862388414889153549049259517610934214879762640406999343563745584927337055166974729129950237460760049164403834365924079567281212449739781119013340667892134588777491153037095595617746712843415705521743152302165748978681513886585278427912135323424407908556238351866431782219260046248698314898067714873911907513544262824712476918658852365744842985665917381499706387372181483864314980587276662603922004637238657559180357976355190772057445210452787128384658524815226708112095825361364850225638806150534828388499274069502400094104523798951388074634008428034414428004792446474812218618987337228246795085919650696711147449645623660264342262828490819698776072873325852355153559843175085478433464234448832734503457450494292896933476569949171498954860110875071743547291224407611533461090387212847898075160372879822372048664064237574547778150926279939646314773169587292127040333335884678606577150935227689112720810428447863374185726615932513888891301574936132509130571864622621549833241898983243255910760111481058529107264911669829116794154585581310032881097166079835971449480072631576963041931509483318021922202803094520990123722794244601174925524667801254201303094619513489396713164887163943146346288186382863900218174197492453301246235170502584523605217720014044377154925)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [257527913490109977001731600,156867727846895942080065487902289962517,2109704938332592719011907380821,4119731184140978559349232692427080817927741764135176545890,1267801728500530117955602392887,11419337354883247874847090308278012628964386620,61388778450205602554958028522312249198171047339837,939912168540301056698789911676250931172202175481718591,272039156062703967096022848,20771544757314843635122287049713473,20771544757311301860260134815803202,20771524945434970015717219730990915,20771544757314844211583039353136964,233348806801897055453456197,233348806928121008575752006,308311357329288577345136455,308311358410152487914055496,11419359132954730814908751963460105194131334986,305893211082586094927357771,305893211514931659154925388,281713514026615199984002893,272039155990646373058094927,93547211785431461686546324914158724939748570212176,272039155396120644710311761,288968249103578128215975762,288968249680038880519399251,233348806801969641474500436,286546265393676358927001429,170161873845864266643525698949733427030,20528096412485771566639798426019671,18256080225828098485423860411017048,170159439540721662544352604926680246106,2228544761004876250278509422427,170156843342767537052582201339877271389,1393966070626132789646864592740314500048734,20771693327044076849675096475051871,766340951198710529161093325392195271149391177061771104,20771713103853590571646161568147297,2287990063621260711210505217890,20771693301655159348601949779142499,11419032457229782902253376256946570924341340004,170159439540719242774252022788863043429,170159439540713198145153936448849979238,170159439540714407070973564272164218727,170156843362579413384408802442473645928,1393924860826250572582211371340274441922409,170161873806250184353375862025226561386,20771693319791407375702859485292395,20771713129249887617045313239656300,286547593396996915873458029,305893211316773275550623598,170156843303152247902792306801111213935,20771693296818570590399098002876272,170159439827960020171019030526900316017,162184964348595311136028570479129536370,10527215014066758554404194714911441975413843827,286549217611318491344021364,1393964076459937511161893945995532849915765,11419359166853046860616916118951880781259351926,20771693319788160748745886604207992,20771693290770251603079254934562681,170161873538816450241506054513425131386,6277772272711649684423996467312628952498912888076920334203,170161873865676141942352573737083348861,170159439540721661954056794567974594430,6277679483068732554071579391441886797337847721611456587647,281713514260802380607268739,170161711735163216900429266714010855384,1393964742534457083734110066541747548465114,766340949771435613865779709824829570448204122681157597,1393964742534358035231750112618714414458847,28272990846011862980319971817498313644925402025967601752234905672107337724,1897368294355426862820840638175999360424525853386936244796042720340697943408289791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 172353656631087821605652597949830921396983554089863199157371784547336463201501910057095230666467302563011083069426002561550986049897783076627154776771760372915787110172974919864532573682998014143336209631470661489626242770113113728588171081035121511883762817976896147303087403803066154062013282388054709085972293599465307149892124020892070163697478285826972932157741835285277705581931932729957222590891523234569685873283595039275286887149800361236537157848726986214250848867000084861466989478405580033148309098093019395804838289858332948437704742395876768930171157891674300708453150521335122005613588775160667296301967462016025803023899174904726154254520051413598205501012180669044362405018424366587934645372093595886766277559598355522734682321683533780760740107636677060770289327362019754780833347743430222662499771867939749038869696563509539631013874177807077818530179911794517863933731417052049326373486358867330771595311043593505814149082584478006021851137326378316688337367703627279673844937716718114296826107860988204971298111917610634791519047781616113464194651867944345714354237527112930188079487205913815610608868337218609486999927540523135162498817373936946909888157442158530477710258951080571992243657102665589630087821261640620744519216780169481523250380703492083831867284417878744509094107473978125274563348390647231043671223088898311084739137371186100370406423006607370376049408046120100434694243475082752005393826366024340434950260300612790549753391727685046475644010539096342411944883216267195731007192566286146450107402603172619397038422605012060863624698242150827855233996495503723977620108217327492195010133597526070273559739830275318501784767809962573492932822264983537583091267881901974136789447974713679028636409600751319564977022371634492246258872484464959815600029493720326086285455723817266992724350208182743101788221469399708976845308781532768267861568876724479436459650386857558583127250489191749042976057002416567428682627050347133579646389298834585288926989330744602400077679970458866207295275824846873013957560811090314269738470827778205313452300582735712847798090624603158684192021896265355615161813255704985961747301916157531911801789045845089709594911717424321592646395333647898972953972655030599465217346531795994774733592669260486635106553047725536178662488901567912357380037727255055748942996273004649927985087267195051095606881578906288824620461252670901439284961215667184473998303299915652495091535705897022545195517348810960418477764753147151877388089305437190448430089217745373491849171712925608758968217024763041155710705711980020343903700044959410416772247074375457988548061917845350112503076760067393397369466348181345853301077749736307554518862739994678866742571514057590579176599843249043090964379848511980977160353495571819014840465325520751819200658028636920680838835178457475244722173680128972607894498280962662113633196147343182265452233846351829027056681122415783648525705884843215663650667387022946751844861299236503478228699361592462316489115044855785685343806739089429103666599344243586812724853826483608766863744577574206671465065826362539828109599976614732246268780890760649703941801747356848754920723612732)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20771693319791555616232189510035553,33832327020620519869034866661992553,20771693301656340156395449304229998,372367600248352166950611056,2535607090125460282161438664817,1393964075891713071575099828878495731427446,6277679483068732554075567643336680222139091020349881362554,1393952113407975449334380693694638156163197,3783443383625320961893233272958,11419032458559254435516011627327549078277892223,766329623133746299368163631263743928827384714295683207,2535607092487310100336609601672,2505885650621572507310127458444,20771693296814880701152400808093958,170161711556881717355679990924633712903,2535534551182082512451594135816,1393946128717572047687004839131638559680779,93544713900517412335806602885376036575912435558669,93544713900517412335747167254609615516091064166671,6277772283674250047232629816964233397342131708605846432016,6277769279556296430734819986166091553388824021549376776465,6277751320624176908599761099286867135703078489450288687378,421287938713895720338772577750410308536559039875240979066413558035,51427240792717265232408572939379229414083437516187921166543124,3451190793542450181112607181348451616069257144732744124666926477519125,170156843342766330045494309517694085399,2228544761005380664431891196184,37783490024808343316761,2535602258997640941664203483418,914759429664846498552329356532205260908827,30911660040112826115123107255888156,85080734143377150074437397927974021405,7493741923562440254588405690174241542358968606,37045295853128239032607,36454927985175495452960,36454063294047040317729,37045007622752087320866,37340731988683743570211,36454639754799343741220,230931840732607292042914085,233350872963457267803629862,233350873107572455879485735,272041222350241805456648489,272041222278184211418720554,288959099356295622716303659,288967953793451003301079340,2535588957566367664831682849069,20771663611646397740450655239416110,20771663611648758923692090062022959,6277769288691841340918236443077957667752540146229807327536,914762088851014721262627041303320415447345,6277679483068732554071578985486656578423262557356587526451,2278081713507107674048165062965,766318296273038641854440794129205655699148890780379446,766318296273038641854440794111064537209194964977625399,766318296273038641854440794129205655699166482966423864,93544713900517412335747167249885735665413995211065,766318296273038641854440794129205655699175279059446074,766318296273038641854440794129205656311743993219033403,7700023915606498663034189905197282544156172454341299317052,93544713900517412335747167249886420212558429333821,470665730144190227113404140586450296162998007862729377189257226558,93544713900517412335747167249885393376449151936831,766318296273038641854440794111062175683640369881786688,93544713900517412335747167249885393376449152198977,766318296273038641854440794111064536866890604019034434,766318296273038641854440794111069259647720033618929987,766318296273038641854440794111069259647720032545122628,766318296273038641854440794129205656275697604014025029,766318296273038641854440794111069259233373473664117062,766318296273038641854440794111064536866881807388748103,93544713900517412335747167249885393367652522109256,421287938664849875623562240403610832483658966974944969561953937737,421287938664849875623562240403611562739600460825717470294478596426,3451190793542450181108221873304708179742380467876777152971260098947404,705972881841122691141564733692151418256672485767045357117393971533,51426750325299057082954375049268860817454093846552788731865422,421287938664849875623562240399622823829229189615078996860856084815,51426750325299057082954375049268949967272580575583095206357328,472311234701511433155559109769008945069072002509810980453069269329,421287938664849875623562240404276176648343096881185375366895544661,7700023915606498663034189905197264402447242557276529011031,421287938664849875623562240403611238131896983912261612848565332312,628634167647026007160281182111957243042444001217292897964906162522,3451190793542450181108221873304706850514384682960904303207394810177883,345595288472596220469103296938889800885457421790284143064197189579549507725660,421287938664849875623562240393639106971591041686699887289667856734,421287938664849875623562240393636997581181593621471113156477102431,421287938664849875623562240393637078730619795006563204206590208352,470665730144190227113404140586450295846058760256994823466232785249,51426750325299057082954375049268949967266972657269706190530914,51426750325299057082954375049350119219766673501988014611278179,1897312203586702273992843517815010565510060980402185655502495361588364090664724836,3451190793542450181108221873359160673422478361697589279371807802829158,10127496852338066614673811596203372291008831755001172765031,467374721029547815029094202221335594816292293706851284199819225449,11419206701738849296093479589179853907913091436,1393948789769840799804838346162281798445426,170161468306618170622274492555412646259,170159439540713198292727889042284489076,421294367103668731377974164935320432967203187427446576636278778231,421296978745726719205586532824939080276041976754817007936881994112,20771623972177255674516876769372545,11419353709704913700258144807062637666542823811,766329988509144741063092625312663626705477434311190923,205410039418813665475201417858735560529251281292276231165249816012733275312325580559395258,1897312203586702273992843517815010565510055529900922888446780070701295290974742997,7725428457685650980925115247263145797361168553468920526365451473165109180766777016061794930890036597205412351]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 624572235237209489353401666160578343752912307544101809910799254828636993374369274665426118364664078408388244155010766810931089197816705809734150417361053911313281363414590472032224745821673491894904632386635810832175703600072105445312758586519181620857539370361016968069405872876273993832417536741824243466755084819469995266953375331174371904484612138141099592932172939518438193951795083753602749283519220607730703035911116165731816634106816639809645718488109910513594338953886114579166023245234536887407778173577210103261614903502606660678383042784353825183900905862342617873517153961458745766832938358233148201917307651136556954367603142015578718644223343170408255647908123633109115934374252472264559909355475831605670931798872381679398847686392397866681485162607457699712623967380267618734949509865797103356576408824657123455017884862245166701190618346465076754390100823633652752188684195950916171934480453854395445931933390482055086007477488847013434710091901447213950816997044616208649053056297230266884606084496643548131578959580541615093309786146588938841688741383340397552008101856526582414744868469298978601349437021873889388141838299036457835343872469252500363424611691601748527926549604094042336458170526518188059944176120952354361125720194839313317769929837283819172234903154774244643019891067380036140721569338674821079455286730322707135303791314419056559505388414241151022514745365213568626381229220131992270456149738593784802974857723379146753947066175815020479446987231371065520787418500581706564972170804634713031388736813987632968615595228934797883938254719256598124320546376397348569917473015647421267449509217020803370030164855394134518278997157597059741792980465335285829098550292763542876310588073160648405727024986510086207130073077819952441956055652955386333841416822509441562485283626156668255930791608204814868779828188687590949009327134100290808956315482423176802852027894071852540726450620571567432224502659157787638086302832408167032256588085227262998376179173460001355984964611832623585412415684823620028969055516433522098646441699410529014391434631544292705825321306833280863865228780916786634279027128070418194238765914981906441177060582820124996923602904378817342197311279133370551585568447904944574954040516592037564548964029717003953366346501871791699536882845580079684241260576745451853646578990019457559774812927938899396025241297036364404869419384150468880982137651479706325741679555337661868680787930593409937879153067542689843658022791219100897022697092065301272511338059698694668151647982367211920857172386281330157513844479144946214747323933985586285589204401270863658129787149136364779565013647589236255637934433352939071507358540691250131882840408516615201792947950445930249536473514384161287071981932239743983600648480012070562094444896438938266186605819308449029532324420401524140142026983178419762750918759081486301096713119681421152304440350190141471952740846949290171621682930455101045739542615151969170883119043943647986567791311842675057776413555191463778288584958167765104287507186984961447556268870551185254790949270965364656268344359407336501219739749662138815418437391480262851756652061640436721957863662582774585699840600372277957322565403975334740004391254936168279375661069348682610159422270147279146276831583605195639544949516761396690422929307652039446572319217727006291254871658502715636212)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393964741236174875829218313445513050205027,20771663601969235529166646819433317,421287938664849875623562240402282010136112064202164833477125385064,20771693246038077581674770077068146,11419359170842434788272738221970079777094380403,421287938664849875623562240403611562739600459054793975236970589045,20771386245370815544668999317203830,3451190793542450181108221873304696216690418402424700015141517427092343,16876985321176862428486895385619323,3451281303524495701078928344314988714000293498895068952952119287753599,231605493601892367430767030982912192288516623509615104869657398204708185222016,90622558043261514881158821554159715648489718197126,25256592911138064624226997632223560796916798963207711372470481199463484261604235193230,766329988509155632093893182184956978054783054086319044,51428221631767594257615698927208359198373286147242346268240857,170161711725253651957138256361872960477,3451289535868881092569540931822850437339385806817930751812766622723071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 32104555717417390553444487550078979581183654443164631649584509531150530352633678826882666844980184584234898325565696295048131299338564678360339880196002115265838325428493759151263604141669032108519552442920942057022610852096856246233290072640079863546879821001970344519488327021295908637683484386126206397656087679363436277635802980019767983435625837596805318849932801630769360588161948939867590955331264653194405676430749870399594575866127891167376531276724388828100153469551079890152452934658479114161625152076563790476179038202701604416144880471666272073738092460613494045403060246130259627702659352361639504317907626347119066834639933124348331029286885824283760241956798501372269006875285228848746771518682468905597721638659268814291401678795185103401791004633452598577845772432783247594794113368244447402893809261653020383493681069062268654766538170306666493595529482364746299700633952906197823432836291726780992244817990309219044566241082929100577977062341575195658968306972232971118256138637846589687141255789811268178931258194279714875769717690757718619185851206496300729134282474342145630810668201395042874829244385490263444900854224606820649648155845452638736049163240626694934276214556201877398225523839822015410785794414976587632521006830639256677507507239117519700516860397840674267772630671460652938952548560330558574323466720136255315724545797482390232318892535401551472361674078277734357947257024092122494117043085353607449787421459947886840364539183518366702639841661489195004557461400083905035153524685952509144027676998841779617517743329093674600398044412029375825903767484607115763083635111021854655389394313223779499866785822432446631849733400083622492504753464472154129061388054998686899749220977906458437683108135592312543401762896300103800633213181542366058216766491623518997594686192893626677111171714001673134175061643666017224633569448445188892947089527229941717007673279806849749826196159069678931406089518627454611202619379846033750660070331477817910615745063768646059944133299629704886025051657806944817295414988730472634202705629644720831448663856589894759987237078787230673602924589754792647720785195979355108417210978705942505470537510998532092293767776569514100876989575111263532171174000283140945230387658290393340509506020520265732449622322926486746224607276029726888456095626844985037191995289686520563521555930035059942251097838549576928795128483251104454325686356834144338231403773678118949181585284431308321757886738822522333855683952951955577331899256965520819939363831029569615288521570343031956683244692993629568817804927004956649302074507900332063651526901898889572395259616820528080834411557544388832280952874071864658975941342352088013994690936634282374913926029121362887684594810487507435355170534203029929570145173852306269638811521524715759107161220806615600182141518823896991604274188055634241958570277079537567012)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419032458559254435516011627399606672315821169,11419032458559254435516011627183301948806704525,6277679483068732554071578985357835852671724836810893438390,93544713900517412335816506405690013373336967359934,11419032458559254435524475879600800904959143372,93544713900517412335747167251952725775788536671707,127330048876458311905407728226488392312510005811740227963305942500911985827098275355733503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 80642918019059395180735279157335089215023240386588681385969723922679672983057556643419165286657336625752276182903833367283694556154563172856389248959656571072215742604623285338458010082956753227891879495040515895267237247727994404344037468112856919458841711109942180268131677178734036957313004745149666439990561048175659171894721992792901180171671266838700396265580863838947109093936323559477571424452386003074359286737662927379997582685311746304945018417780826846628174990806228398815857973708455488034027636627676229657751757115231951083442785206751152528917631815043541902518724794050859705618570992451606774781555184286682304983669441913947816010600846777840399589672839308284765537093640348054770730494540774406724922296497556250369319706133061592805364688175808484802274626703438773908814250630579720902118617353108634408783670455036865207003309896448771896976731634568646554679431629803084174386550997634517086651737848426635788360758165446918561385881884887790468583167403209643067239380232590349637109447547456478261629210225639861527429689578514787315006759836493397941294606945163139711820902745193954141974295216923747829291762108731037557798718702122287447740301630639679816056220380732156337756908901785870798298931001771176870022598555626432785932912143962174805417142188084592547739783528548177014967141638780580295997585323516968980183604206454398307804478806939721147253146238611987346371041605153759670055865100861678495009136511440802746507392072834323836239729733153894686485384390546145430552320655386903691763345479112476581230138905988695395933950608523009776098026362273530590693661986353679608353007705260146095900906054680386717414876958097070450100721526519002669031213991973826573643972995703198454808243854806581791054681405239539899937010091842067787844475142056052605148578969404572909664562408144219600542230688210529366089200182229061051664428639760971305666653164487201339248931157525261552020368740058622861139104068098760017787356008993563738155017752165756621373277373406936930452694690994755106156607963124981131768397652186934163763193773556020830618290728323078599110857902532497491152442717682398645723277072481131142883741127531211697669873689421959892532947542215498088171199016696917518967537461859731173774997542016386518823093919893198094123911981360569892672961842512046473195802363398932895375163986277971107638955791115250095111614998085605158610767492568284629396675549560906841452763083227921297492960472233442535935640800509243683580771578222296055895573405057279591238758895416183830615736113748848703285854888948325367174121715480125130228991485273078967150503685030947714984314646288387804867100962121585965276807064486139403006074356611312328856767818015206253882177358056328264850396061870699796662512889932636463971612745313768427966221245179765299665015902749881802719936644266840019198252)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393924860663971488710450638083895942098480]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 49 s15 11776 (Replay.Compact.unpack 49 11776 770076885530866235370376832728174720104433981528297771395382286128326629850109188615963464257072703782880017256619331449755620949958497208815805743671009234693232122476751043952707763338906080188457404955777548506951140701293576865340746469269130627615576083151903358891885)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935527435021789104296130090581161024684032 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11824
  rw [show get s16 11824 = 115792089237316195436627847391101043935527435021789104296130090581161024684032 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935527435021789104296130090581161024684032 : Nat).testBit i → i=29 ∨ i=40 ∨ i=112 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935527435021789104296130090581161024684032 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935527435021789104296130090581161024684032 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935527435021789104296130090581161024684032 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=112 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
