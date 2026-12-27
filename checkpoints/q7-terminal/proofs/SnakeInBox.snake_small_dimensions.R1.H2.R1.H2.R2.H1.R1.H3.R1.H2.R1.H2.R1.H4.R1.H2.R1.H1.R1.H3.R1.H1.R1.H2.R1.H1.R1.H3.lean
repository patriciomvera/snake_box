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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)) (.fork (leaf 11545744547843) (leaf 20342374440963))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 110511187370117)) (.fork (leaf 110511187435657) (leaf 6198790635083801870468)))) (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (leaf 7527046286980976582794)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 18143082815497) (.fork (leaf 26940249612301) (leaf 44532435656717)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 18143619751945)) (.fork (leaf 31338296188949) (leaf 48930482233365))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 119307817394327) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85231410240267290920763402))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)))) (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 88521357615255) (leaf 88521357582479))))) (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53328528744465))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768))) (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972785569808) (leaf 106113677910169)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428711542787) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 1351717)))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 25841275035683) (leaf 30239321546787)) (.fork (leaf 56628003282983) (leaf 56628003266595))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 57728185999399)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131661))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577765)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 26941189333009) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 132504104607889))))) (.fork (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 29140480991253) (leaf 33538661720085)) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 94300641436780481776877592)) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 136901614297241) (leaf 106115288703129)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 34638576050203))) (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 35738222026805))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 33539064504365) (leaf 68723570860085))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 69823350956091)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 70922862583841) (leaf 70922862469153)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 70)) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 57729259987013) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (leaf 51132458688581))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 61028197556295)) (.fork (leaf 101553901350691461298487368) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 1744981) (leaf 48933972369429)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 1794139))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 70925010329633)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123709890896033) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63228831621155) (leaf 63229100056611))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 65427854647335))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 9150634525732254580904)))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 67627280851019)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004481532075) (leaf 1941613))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332299202606) (leaf 140203907735787)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 132507192107241)))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074417)) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 70926621024345) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9445872510601273245884) (leaf 2089087)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023792239) (leaf 70927023792191)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 140204578824415)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3195149)))) (.fork (.fork (.fork (leaf 3244301) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3358995))) (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3227925) (leaf 3424537))))) (.fork (.fork (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3162395))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3178785) (leaf 3211553)))) (.fork (.fork (.fork (leaf 3359011) (leaf 3424547)) (.fork (leaf 3211559) (leaf 3408169))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3211577) (leaf 3359035))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3522881)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3539285) (leaf 3539287)) (.fork (leaf 3178845) (leaf 3318163))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3457387) (leaf 3178861)) (.fork (leaf 3309933) (leaf 3162479)))) (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3424627)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1105931)) (.fork (leaf 10201653272) (leaf 10469212167)))) (.fork (.fork (.fork (leaf 10470088732) (leaf 11678048302)) (.fork (leaf 12080701492) (leaf 12483354682))) (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 15033171975) (leaf 16107233392))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912539772)) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 12080734260) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16644137080)) (.fork (leaf 85771570872336) (leaf 95667175669776))) (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 85772107743256) (leaf 94568200896536))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 94568469331996))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 102265050841116) (.fork (leaf 10469629980) (leaf 13892812828)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 98967589650476))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386)))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 15033172047))) (.fork (.fork (leaf 16107044943) (leaf 17046683727)) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),⟨(m.upC 7 0 [5, 15, 23] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.upC 28 0 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [30, 15, 63] (by decide)),(m.upC 31 0 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 56, 16] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.upC 59 0 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 0 [63, 58, 54] (by decide)),(m.upC 62 0 [63, 58, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 0 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),(m.bitC 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 2 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46182978195467,81369497767948,310099059052557,327691245096974,362875617185807,433244361363472,362878838411281,433247582588946,433251877556243,50583172648981,59379265671190,332092513292311,340888606314520,340889143185433,393666775060506,94567933251611,94568470122524,217714846175261,367281180872734,376077273894943,376077810765856,57720213538,62015180835,62015639588,62013018149,230921334984744,230917037920297,459649822396458,477242008440875,512426380529708,442056560644141,477244156055598,512428528144431,512430675628080,477242006474801,512426378563634,24430153779,28725121076,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,178141553659966,204529834561599,239714206650432,169343313154113,239718501879874,204529832726595,239714204815428,459650896138309,486040249208902,521224621297735,521223547293768,521227842523209,486039173369930,521223545458763,21745864781,29798928463,208931102888016,490440443531345,477245765029970,490439906529363,490439904563284,204533591281749,208931637792854,200133397286999,270504288948312,490441517404249,552014168559706,486042931925083,490440980271196,490440978436189,481642737930334,244119770468448,230925091967073,261711417544802,525629111111779,543221297156196,512434432610405,543222907768934,525628572143719,270509123407976,239722258862185,244120305373290,525630184984683,31947657325,33021399150,31410196591,31409672304,31408623729,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26577834105,26576785530,22281818235,3664450022650534889795930886268,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312835670164,257312834621589,257308539654294,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,279307900653733,279307900129446,560817778692263,547623101763752,547623101239465,547623100190890,560817241297067,560817240772780,560817239724205,543220758712494,543216463745199,279309511921840,274910928015537,274910927491250,274910926442675,279308972953780,270508584964277,270504289996982,560818852565175,556420268658872,556420268134585,560818315169978,560818314645691,379611858025047785011482813,3723878398533908715133967536319,290175845748689986590642368,295012731564574974149791938,218841106616742743149580485,27451673835331179581640,394127675786517427570020555,309522645737434884140306636,295005647204103767823323343,3367337155829698736959615799504,305893211316856854812102866,311907879299243541086212308,23909610725211147210965,2416152791,10469216472,36780085466,38390698204,40538181854,44833149152,3490025698,7248122084,37853958374,38390829288,41612054762,45907022060,129756600832237,116561923903726,116561923379439,129756063437040,129756062912753,402469848453362,398071264547059,398071264022772,402469311058165,402469310533878,33650680691584670011639,31289353326164871090424,394124871286943072905269497,33945864629959086248186,191337842970875,200133935993084,186939257491709,472847183614206,481643276636415,468448598135040,481643813507329,472846644646146,235322603573507,222127925072132,226525971583237,235322064605446,508035851194631,516831944216840,503637265715465,696978715159895089184689961613275071385869,110874169614,37635807919851809476881,379619974628471217820340499,305892768649057683332469013,257527913381994995692802327,111947714840,110337102107,102820909340,111947911453,110876397854,3733767402735228284338795843871,658865096222756303902982649870322852565281,114094936354,473913975381508598435877155,2476177510334555939557612818724,494455678061052546466844966,115708039463,24339961177120204072243441976840489,3723878398829110705291095970090,2535607095586705494856107430187,2060145022143449308805405741356,113021456685,82956423470,1911606725867492890238977347888,3050424500902124420003460845875,2535607093520111635270021222711,301056917940763964056211769,291385511383846930658562363,36750364204313750999357,278084965896596592349352255,31288614639056880046401,3268312835528038054057002471747,85080896343200216257398988732896514378,102823137612,305892768721132869556441422,110339461455,102286266704,113023684945,102284235090,2436495720376259463441191375187,297423793991242605182685524,696981374102803172644007211920283954680154,3723878399419406515649801621851,309521760167592166357209436,172140299316438347488411480975499989351,1535532159668710755579745594976209064825193,21013012140548866158605848669196656,28042366043830084112754,309521760131563357258617203,2525669716493522697844599492981,696979375635865440794415236090395668844966,2535609505025548435034754519463,83086161844304760700203810415336296874,478750269027835068952154539,484784271504135513069195693,31584537260124330496430,23446762641284667271572897463931319,21012873488846466820699227309609406,2535534550296548724926894313919,102285480385,696981374102783342633197795423551758406083,3819501137640591813,9220600760447984334430133348016086413487491224291411956171,3070237586602510439716137669068,17038820250582569804494477939956721916102709713,2317700629729882809175822897618,101211738580,766316469306625614698623598698715085675075199803232726,3773396000105323967912179667415,466650384209916075448603096,522716255105494647189502198917861308764636,2535609512110016986025940718047,522716253564001804333033076292037090873824,22473206980309387091223429402202599,87787213289,5069029470687785458204158791332444771475906301884368515570918853054961,75534425230103487293947617273258435862036447604095924597559796,22473345632011786429130050761789947,20690286317517151568057198860341756,162185370026511246986551563982979011069,103047818985187280034602519079386935027810984661503]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23538052847666408013636237879719723776749880542043110003297276043653458693844409565251423192228710517826049630836706145785083011464507460014499611846101421566961665188169400207871410222098530060838352872051064725612634809293865040676819571355847096454712934861490081970489086349301834702892367567200196154976036057116416686537489886734670545435836124084632000866765434911378080986439548000388176539910638754626950728916354667727548738915158922151979254577014579069156209633482875486675216122791655586692549872007495231627173935648202902828670429495248357437728344448307481545710899521044996919423020228065367847437624636797416952133256953082732425611482794371872538993369390461950794521226926522426011515581437010301325543195955913821688761735193006648543023258084476658203202734463422952845125087144064561971488313582868329422179708867371594604498942532700887983665876107615898295947590509219033141625948074621063414439761795394345755483639274732621182606546167012309296997482059357690609270299302069797701763748735889949930729060975246359696201224722556552247367067390036779807262065368683540524166946759404372067208635419591704258499684041042788375712138169048655324152368066670854659377591702150978514294664841932474937054205129900761257654896728968123584821879545029867130830820500688689795777250441960060015202492415721646770698303147457111041872696696722918150969445013954304913299227275709478171532112463442519680039234797973827867585340467116158228104154987805051861118111820668306709523714064142111682664675987228447194022284659143594315132417804064346002874181187084311701886553939325320603460332493520883555580728469922263934761345683932609768734885069957257061868466083626004278345780839983178417704594127969740131290263734550917843922583918344509690657342510334088143258374033275944439618111252539623520167752321131063833441058647055209901032817443297992954610890586597336433389667705489214393485638195430855561346751202614637384885990312285445592310149602534888441715248307321412684780551636054765158137484422495319980441019104534167113743781375503381679636314282694008325439881170553770636437424106064184660468486199312582735636208216172298580627052642675671402710937860656096328228561307558803564961218967632005540838695252297085335935405773741348235110605598028332129018941586911623960916570195511544744565371663250700894136468233710903428836524510755508502432140484240737846244520530767995046516395757973459640755973288653983018563013444757850575405857322975319184251877305631868500857287542834375271815967650170680092824864067446038651605232063542896340797795484460430067829578998295132349103799215502800418976162482376615073446030020071576593838011960190005705874344748754005474737273345485281805072897853417260151116853662924098279290954073598131492348970777903579571147013399130839329895522685140616074694431883308994833461399534291136100584940541455009375658013316824072890016675531390571293935971017936582719679000405779456808259194288114491899307634516392661526707902877712926321076721772951346347801384800655047614662398525620131342359608256369707915620516764204167266052274747489907862748767204263575799097059572829598178730314851562464515956975076841050830621321952734178086520289963356886521839908727578674441014717960914509433999568428020211147062191476198331642671523946397897738622657820625152019989798889391049558567914668399303726805780076941224247528144892571291286858558902709681552511414057180218246777566691643204366170641743528763458923894051252682855450057578036938334731896035360027929290111137570374864897949470632252969194642278842141736803528172006567989203328342263627804611056834026354396393465542032366583509344519209145621997230628811801609099255687148345567960690870348873579108054795124527852150003176139932176716118102492033226917717327390814964691686152216547610745407098197794606170379222949081212945962649797446020640770087339850606012270028410564044707368718475365296147243875204535618755797353868945678275999769815059900518674683634791113849113153372093917249087967395472280619120858676798412556290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [184103351417151874744508335306725003783,113022505480,27747218134252147839498,2535609513438380717716632736270,6277679483068732554063600046975859572663636650024751239696,184103351278502590344545744518023090710,1225142811774249513524758661806329927963159,1225122872056198905025447050385567318413851,31560479225249853180377613014798880,37783417958417406104098,309521760131528172886528547,3783299521305122794240196153892,90989450219100958315668395847585992328857545544231,8600633083084024076584563507335724,205711372743580707847408334577608870718306482636275181772261691961,23446901292987066609479518823518786,2535592580064073812629827588676,374189000131010700721770788216448054753239539806999119,2466236504464184582819367490131,24501764877506079494713451443851869,2535592580064073830226040197726,21294283268994875085717825950418589127931586391089128138740332,470287788290532664729211505,38483090757722106410926092420861934183185921922033039576581467085449549396782821010682794904047448728197381886620,133740870151961226592904768891729947332271069926046,1812540086078109516275227169439,105505985184,20771653705709708188292620749050531,1938474340153056681989179226570437772317349,8600633083084023788327799076557479,70456386196766507361027466607900889774,67797605706495997883648211980384342706,680625883360314897316262491129409117262526,309522645683378482124133055,309522645683378482929439424,664302963572076130396118206641637491348164,309522645683343298557350598,2139382857244862184151906390727,102283776712,680645826161727554313344698854611398824650,348471078423137921349938115633373815902923,20771653687573164220604610439746257,83086648552810605844948581005076337372,309521760131563359674536672,233350725533615477018628834,81753850605307540441347916236635575012,7993870930156830243454166985637900196607899627997876130539,3723877189608053071708579173101,309521760077484981921518319,309521760077451992008266480,170161387157184808187556202357419348725,309522645521242299274334967,13381841043979200095852115849006586536620331771,461828407236833154376340220,3763492480381354750471275680511,10304702164991478401066422056653568,111948763905,301056475002715806500066051,9342467005752366566482008873604146317360789168813781422858,309522645611327497235796748,20771653687573016646671820025697042,10304702166201142054406405964436246,309522645683343295872209687,20771653702081897369456455469699870,7699622802093256750597615809299498082854443494950079435559,83086161844304760700203810413993890658,939948706973269558467159871535376069480447021066359656,3050424501049752422387882791813,1897361961644262872445456349804958127449492261996660731189474277583222472452772814,83085593758555565325528826153644725204,1897368290932093266717525337958388484126028303970763069666618893391303021430969322,2535534551182082510257940075499,37783526058004213339117,315254381914865651629227768634269833827824605825950911925887923131043314785003287863111754528824556139569487296992248,766340951198862980313771712771392048622141386212938751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25783670904884269628199798771624490252906502772448822407897154574539746264393410576438620494882711082873515099988831137857684461222147523912514889224559253490475968301303719202612058827954490799565700225855218251923103334414296471699818963616151709624374827777302445496383341153792320802846059552111950418081025865676011691254630254470702679994282828780984838262395095735974527707396325698390814434080097942828863411720643919056045018350429362117083503077622416421188917699140575287624169256111798273726268652403075004864954495245512862755451444490677352534752630418764978664901207731183104329938299340387060559471227544437487627688074599149285711396062283007661588023380271706491213196497009428801866817292717476205805845376540503010907637247731594029091544597919751034168034130291587981185486224618786625694919509628519907713643971192882154427166979494742180683372034340760853596933886139479730388097628443552683151529302230200647780390344000220900349973842140393809860173434985783943986270836826939931435320059802038037061022375359281983233911761795407778303466430997982012201991353868248763780535191871988092314715882359306578213000300308337435028426133359157925661638592974287476275530767055365948579520077959869175443106588323783964895183958742993064502144171163830762090629281429779892034833485913266197251750819268472823282203997555871065962025974831209209381102845124365048492047476730533419913505501970039338936367312804023507133366862766906630151023291638141275704408315826593516382150763217183485366744914854151760773237721913932680011317267506990578248010597069451715706360991902560369861965255452591602726758471223569120135221192135937675744557778825424961669606509572895818900492228722671377351922614627189151735377701772335511664040990201458799946479452557707276484790414374332046204238812591498921167120351705096396060042336311272355682910166648692434478033398678700616201318132758465821994030065154003485496724197627170002747754159412623727686549826939714769650640047025651482995058507437140783417779154922430361093995894755871018218113813545241028643943219331129909076181516939488522236469589402011450773046639658909655567960864998874579062969253745765858914586887082039048228890627304954899996401453925788981786492832066352566615707143015155310746926453774131907769020777988959285996960167811554033308089168781059538445587829084967463753305250515998987888178771573494337621754410226875373774665453202251424564999916915672330616336509482968493128547635981011569411810572054582299876852403002571270513963564387090409128823214599176692288712303936170995599906614420870747273814700085646619547062216575936007721295483880471862926393881286524255690018308585045312193837299294296999028047883454385131470847891202425809727633825747512709855843004281522028737199179226586356893912324127041346106813068227239887810052493929819156249796676318886280280146459229409935286232202937944780936637359675052278052659983235668802805179480157594016546240882127636963416278480660441963815991977130464089406399845780626990872153704322142259645457)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8544962683594654089036290616948990451847735175223629241133521670841672833488842726851996759266408,37192671763905632932970,1897362865496964395469289081969140583293923234631832513754316622278649481800062076,1393962083591499482674106430390532521006210,3065266480526235394761137957006187721041746108068002927780,20771653671856980991661840149976400,1897362863177910272457780264543145787535456725605181998156772759321838980038038895,2535534550886862543083012658544,20771653682737313368193502722332018,19797493857452180357032899745355125,20203587674081168312892073731560824,8544962708958442702773924029273063109351973583935654065715508374082383168692114815348541579761037,1050916911331730599179641028862629821191579,11419032458559011026779203539030880924591756704,1023691663522311686575679812749209008739752,20203191571962488459181357434869162,15543218832564646204019206851774418119942264712444403268007709462254014512622435997183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 133690346979684930353592838400543414576045343723892050567492864099266410427521539158221593103230823725923019617330667384333926597349390318936086478905499129547502880108884093190945034721067068527439360398813040083345610336023565736274290708407912510685640250547348499443691801698732562812580366272620535935996669687873657671219370296181924592157167771391466625355966037640443039220172994045637086448739334642661858082074439595866953387159627293944966053789696879507735852448679227426815577661760493512858975005852109253052853477847315808606388578605135669266267988102692356339420943602357862590280393812016136308450580301489573981116367477636869636109483033674525566148073948381958993402681882262390030844848017107603276004272667254058090885554912895697938473592732775922014912976706248073104442959218063059587297186640705309713176845415345725474596387045092677007165635402853331077687178862946002684082625031436985114172684397304920442231554250542131267550640066721983581519169756610504261609947661893686110338544883302843447219408556616296566596149212669588482902711616242184629337288323955952249076735408733650739467418701190827193673357871624202907084419972071625833031454041162563215818920834950188710566109592758192237318539845716990802862651990337704732594535314301028038121679234636762757934823407311525593123944094271123191242354664027276534656269754336620635268398102175636053831904320264025499527757978934593064316179590911322823062235986173592758017092994912067647156015338965076642784037355008657407224582683384813802698289937235829682679778074570766206724984465067768656999243970290501278614094923952404466423259852574112783485925211862737582651425310072687833800150984606167172697003946520544302952394381947808725258892114452731233443650196179050514843084315752885931057569050001927906390718787888548946930118277774703553628994043585631373537753824254289740957846965224600663792256128826111715829069503960744193516312094606285687506628739717851604036929152731345102198030141454246534740048942604682648864451915048809719712306736698055740230290252907488936175032717053600940193537792438849474251494904869892049771020018401855270973303032902923582672808596013744277714163919194079930631991678241085121579924572687104728050312825939071377756143861835973677760230603590201880659973625354055148197508506109467804471037968733440727128303787223460303961431510470923560011228887857036062442544436667229119048237704692218323100679624279619538690965316268758508748133106494250773179517470396807069617397660097328486730122110201505158052577996419931367723276227450132872602563885565064077055393825478645037699990233264044358827158201214191301652212135344476931473729528870909545359672048570374877480181618957489239314971072193877213173369403174685276)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451236868674440501381525534070852037633388381792931022130541945591309,256723822193541024027162600782067019779314252316560055801940678176,111950075425,102284039715,3773381483992414502928971339300,696981374102783336583550588416830081209893,256723822193541024027162600776749864387448677451264830521198384754,75976054388,7545492163724156997104873815283321,17887266651093173208775672094000229956010186491,11419370039935455608800328558827173977478698775,28272154980699751883602624395636860129102020872558458197654520567563720554,127326466636040315113714661916469519364621171236802613935931662363714155973070178872629177,6277847111460840096978024566189783577067192812841323763653,315253479725872958797963781969366747772205984635656656449461914843311346773075605919261326408212892378677128135317471,38483090818206152806252252083119878540932525479636862750856781493881918913282969544233256649620874648803405338601,127326466636040315113714661916470205934596466032660012754185376432974343868574080952604669,143970757186954839218297114669782236120970495662079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 21322603796234889107498961214412939881336560394574547024782585278025694179635028341449398212355134961960139991182196060438947858820105904181706375467732042059047341983260668841388476921025424344318548742647504608866653555682633667500092274112337381691345000757476310610080919633162752543030303169244583036754283376299612581077299440949033554414251715451082046492846064411752312166748773325587777693520162657127144981065794608510578919341827857903609106043005647417187340529564666427417856032708008753729074477461083563131397927826712635196901617268115336654154335703534492115946268458151451984760832714385114944085450184511061992252164170503186278971653801057496165112778850414302002003829189143102613184839545288370145576916952960083672181796878387522561082185919379834731320698998631743880007449320379048069004399498269161343045397379307592054217116248854308106915954385809115935234361339812624209603133921788279175952262117411632506139400271566219100652964954121480847233253340946861754593826798855138184902401974428270088312829963308322677618423727294925908364231074446795140938033769441421324819019362432725727666579759225082367566190348435091617778124672382285748690250647838165472758285184750296441193751103445036094435887755641646405847611571976386103697067569679141451486596341307777932552223017646937045482854847179313028662690800181409534792020882592423601488845085753564426514238626062204063087459554991761770664750426910885688831932378045348009214617298389247609720582902724892518334609089877561412548069530500337212586582127630052650226009601455087108429583744244160294199709155912778979845521016608186007250729699770246673865599340918091306888415823956024023406610527209824644079589219213344816005023741696097246481429040365892775659885027986493592080767991883460717244438098319827288809131420940845387429957192659630464428869568007050390440153457351185863370892453862957717269457731598889308032285166115123604071614016918443796300144205513092176018550715271719502030854478950478283648917923041817649018436620898370306888929252245297382685708675896518095117903198888091320976848897953186710972705142708731955324747050597052247643395161723601874493756577521734562315293745952312270016650475603410230951611628460926015506839166629251176819282158972558575643355894134218948650256837746683297469799871138918808727839708011561175488088240093454968596550206299800252345677341373931533277957568672371339533517584518637405772844506558946052709201045226476448138767616255354459659034867691304307706497633764599880196929907304559416762824913549667321576311813263916508570091719740257919504485138121894175321488830041952008958980575981957741102843599617527927242680275386063352306577304064379579784216287958137804525005747576075424792823450149191316891563540875868)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451190793542450181108221873375488241614449998386911677038453496125893,1393924860663941745500244500230929646361035,309522645737421677652580812,2535534550296548722723844037070,284085600743946679343534789773381052825781531189361613415506391197712222656986,168163001349088952546393423421583006174,174612969969571855224400157769009166500353099427562147064133022460152142502381,703361880825585543096454197309292305606910538922537700042016092607764906331387413940840114716454349314559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1129945325628765008203400158227552736464048272066313641976527188484313885206567663114946687219432224641799581130363097802454302168633909971021928583827050338931551879688811160043597977434809616074382386450172250270177386748389873312930420109530842663096780287366158102907706019800028442201130375612072179495222713765298638278891940382390073517063348893141644730543569962982034589131725913244531288152984936201964789764617523046375441771441687816486971123429282769645220264843783360616695160392491547273202161121006464525401149221493084872266530950720236168919364891833428947887779016000185548914854572639846812966209594249493577931316536436696882186868965232597710029858600194402551078528673325985371868214737348743432545396485088417925667499328983541745105675190857578520744323455479216748226810526343737990384546674869834490536942419224003884496425827519155415119191607554908934036439134000896684398816731923462824335047788012930340656241559643315652188587477790597356719834858534903834732311786997995987947519159972789188247917617334684202861813154339253119341868338762009835718430641761846913458054630308099607298851240714196244709428384187740287949732738636377577723078270258909265857006633119631087454131780711092091777985897202732272585496841313513789219953518359923174980386977949754548005371044286605975720563243442299710713785967691852743242159397980033133440692834722701257368106863356900033660966055226357489456938912961771256418906590191208182833068266461771676757727296297250826178593486506652063556887951469109122127516897312241057919076644997560062761742434053932661070515022549983180232911667310666197304711014584142571031168349066010642243271534882152721528082948920572189691787828408259013840692065632546632858791616466931020394633946882955523617983341471740812168089940814737923407290878238396725091339738325961086681332300136319218206997735037659384074431600758706911135354582161975486455831514031344526589123389640940889824240160909799908347216571555315716735695223704779887560478068493637334295158031267442113119847983320083745031888616114522197409868821676668207829682745317174347080661728767763913709403113493003482251956063880833144814722825565135288098457369712795807659632407822413600620624723521998751848218784696922737274794389236131418065858947924867310647574806643553193277192401006146630713083914683656610081753886332049841445392444378583733156173804819516341192074808514455636489776921745027068519850310383488083509825716904314784846553888834209853046650998198843495781400184902307373460423417176608999663942212029709422201224179352054545622001903265494467967937583718452857217856218933101142470581609727671252839927423920456111788069792391067172866389019888774147305401824098090499697163308796601379138349567692)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4060590826956706340654743362086,284130628156466261864094247,25475964356764217491936660864539189,108162495843881526541288926167393712333910740048462,3525797111177821447951515523782,5397352080218443683328783474561547331010960077,301050276302176920407775986,114095004403,51426750325299057082954375048051440804552387732632961934596852,3723878399419406515654096591612,2525695103050705262472007457533,516748694338822695588819555621643307651793594495230683240898927367,2535609513438380739706865818376,3451190793542450181108221873304699539111192477104696426255837643053838,308304126367774272855415567,19554471362787696549711341926357777,46773449806549502104435078530350984275945695025942,2535609513438380752901005351705,522695650286658414643185914638439140170522,297430878405763610013014811,3050428136091370625695795518236,2466237713242430244858865785629,2466248593574806776521438141214,2535592586705838537843216522015,11374735857837937021520115128706410372061666086,2535609513438380695726400183079,2535609513438380695724521134888,24339961177118580650671964993723177,2436495720376259463441191574314,2466273982050450724810612579115,7545353512021757659198252455697297,315811281952704645893869644507822656986003,308303240906033336071003028,37634654943360616012694,421299789955531916353617294128683609907293033810643441198895111160,5069029494792714319591897822206218623963673920018555909694541277567995,10972968550602544600430263993606001666227575807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 632040784582005359635404580692880941845393542084267190211100227319854530461673691681917059866687261622952919581564263422589235405981568671414097463458305285669124709209163861810440802957178728115507421393276773390277217089655967492458742797865664673644741422125972661659525505188257922447364632758529271675875778719052969310612003447057783108265669578419517716563014376038027548947478743973289582281983081540514962052049761459812237437821030752916245739489265213024466508618547211268777087934149317900644874516044436734844369666614612843389884455613722649137278780678098103703181602126288174375709716991283651901781689967042540067139286161581756940741412797378215662268513409889220131823961119314248869115044228147813148546957207524992198888009101707485164917587186192414523097858067136703332037492460405895473614267645657782412432698099708168577002398489528063057285122188136189164213414331777811927967698190744491644910955271753814468300750487891685843034188072415748857888860982250757305100991625629561255312507633085226791316401532179977415742830522686976731465420784060319719558860111492879554925517743660381094053668612704805811532010646349998881819073343631072949694693153295776862931938532095015568028483623558403320997077510324147124034596092960802945031835648603776632484459280607357015544569283120241173900195630932211785148349308292301510095669671905617667571019791526315794108400362661144195292645079290084687038538221428253750279307785906179970489651592619021811314529567625138164901884729057494698811170030600640910616810571555014848582061936463689474140016539273676266301124771086659680939744659653928429191293954719313421226232869712580914015743398073824094886930435824725014292228174897329907145410415918025403460798800819070383129425913333676975184151842780357863245049023343257531524554668189379064020852695856239829123860209394382163855363551285262686084421582344698997209768068647007720739158294942792612621248282740722196792803405267242649097879986375219743920351803909734177506694191680727168856399346764663326675061465495558386768594287879044073455021300779264871639982903290163024287077375542572607984718100804046022289567845844348729075303371570976112846297559657303566894290096128657814967873682339815694976804390936119442854302835102042042465110664751863752725652259463608892960879647480328153703793348996408568043752389813663662310181216048759771474328150568671726533151167896890328378001160324123674286547697128696450300288067686857082551702244563588661146356651569846394601141804300478533113055194429205240772972373110484220439663299718209619057671946350231740254977764510745969921185853434345405942601406354350530737202922367957343472237771400480940341437577005167745691335076246916992067899868545132216401067650420005213174459741798333060606609468448129239875537989803017793765482848247923253690785519723993553744332466525814335328040845615581548270242136889364444)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [114094808224,101209906337,2535609513438380711117683924134,309521760131528172617112884,6277679483068732554071578985357814088612428561762061032950,3763492480381408740881655832055,3050406367162458202950262496761,309522645611314291016179194,3733781915305984538622387297787,2535609513438380717717438045692,33650104160455031430654,4159629665732441675994727587327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 525295370721421409748455182468851953847874180839324973782345780850196051372407587465961949121372656310874269464561096692233324336468585732211361065445687198429369035508216217139177181548555789356563437484101712478344404034695181618895989520592377701782699378360835839807507553381226133796705545996479418088543840719831291741784206385710306022943885366099509769865113910882303648005284291483129851985364605549280052657607039263884995972607496406522973339796703476744970872624754053661358673845336096642671709180020972599870786217312250447765464013362248912772935689273192910084945600010104971979323204741364284283267024635091294367028884633696321470553929858333809922279133101462785340491283091830798609991442484179244072282785485281004325430959221571352929687368740816852478940289104951030379510788360183394846647392161383698012539222837336120923441782094928259227939406182311297039872717839801706609714813645531714884363445139334823057079861679762847202922936318445064696970085121092196419111360792658225153504472490393823979227014932474698430732411376057273440853821761280124084861955670509773902449009130632423923926141699318481065464915422360350306397603972204087480561549681900039362705723708901628126253474608256835518269934320621094637681647905682349880799134519846489299328388026219368808957984043300367894168420692564083547293573197730653170760797417610135958471149457632751752559906738883676106666652525766546406228423536769332008908607552175432408170516847925031060209302059192432184341068641743222044780719638510202833390691004210104321135414254863085575064221330945950036588537041086476954498977673039829513883609196459891748133231665195881214058582253818263512776966914204328097840607454481146583511431306449805014080158306440235103083706412776884792259745106941601152523374256832016009344471719747835293933425871186761734980149803262162306219761495841498983882433826682160951851351208784559448015535606545543589436302445323585000462640668262814099526317617034904640048196814633622936005728690489200977068165764009841917259117834696966608744840169868518831169784219702219115348428240343135087437795736232392135306824494738158165090983936949049386540415274524885711906300062252179346152096450353199427461829503567957004706973980598393541710922988999038229309864630792898177469441610065793635172892628772105788807019905153908545769079642281695782389229055790318650899272015639141470917871974385750629762829382132632715549222788489554359972116803033546406637106789154462648309581864146331645101962445525267843594815176889998491381619303470413212584926267002050573490224253239239833135231738472256372116418048555642750288629679514789161703905479332837581064889206522079769672796260769531459236626910111165923116853435692773275224907042388686126746913831753923801298125653)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24989077542822864908519858592587264,70456386216624323759461067773664435716,309521760131547963826413061,372358007887384040822152711,115170385416,59818018515166774244110451217749122574,30992789678531565930422283925429775,116242423313,2436528362258832773967503990295,479948568225676996370374169,479958604479581744309411355,70457359891139638563532955323616927263,115168026144,116242685475,3733752895034952956850416655912,22717170333583424789525594194353705,19797899912666431536179420566298155,2535607095586705494845100039724,2436488466673677722497690836534,2535607095586705468456820973111,1257898213499594034883698892346,3723877189608053071699988225596,101209382461,2535573237251068093547833957950,3723878398533908688737902829122,116242882115,295006385145928715806056005,1911609144309554043844301954630,2535534551182082505856134979146,309522055369566930322857547,3763492480676610742045980368460,2436495720376259463445486870094,115169992281,3773381488715303467134850047579,84567301725,3119749143249625618192473398878,85080734083956028483959120700346539620,3367345621852282965716307156584,3783299521305122734857977962089,3109780340941191465814249512554,111947456107,36749337333016075902574,27747218134218052378224,257527470516024240295747185,305885979580639835958943346,114094022259,113020542580,295005647186089369313844853,24015403004543193405159708329287286,30506011840789780320504639868673655,24015571418791378817272311907098233,3723878399419406482655862365819,372366714822651027402137213,309522645737434884140310142,116241768063,163514598081719703039442565708676734594,34831632655246777523844,3050424501049698372594478259847,2466271563903663596975080742536,680645824944624516937202231289189549874836,84416120145519756447639098199015988886,489630011036498777707060893,3723878399124258614864468778659,9317956058027188911068416241286539404453251273538647957163,32470161148251430592173,2228553225847625515833628434095,454574999821002989960437426,3783299521304906568672933289651,114096774837,84416120135592052156078966266611769014,2436495720376259463439580765879,36601258895891119218361,23909718829193849740987,83086161844304760257265753474571837118,680641837828594145062787109152332346171076,23909772878986988363461,32321614270791040507591,3783299521305050712447506161352,256314707179050564649098953,298632424662947662058364618,3773395996563116707419159273163,224883226236858982200123084,459410703171527897864085198,295012731564574974148910802,680637185043761743939122031412482794528467,30506011840789780536690616122515156,33060384698677232180950,2466254643221347166923028045529,2515784337298990773598057012955,2377133843235266624492458090204,301058983453555100071370461,308312538371242875119607518,278084522940441686430326495,2218658173032152608243228483296,2387030109256473946003744890593,2515764992124405432535915306722,2218641246004390461198912331491,2278072040624018564600384331492,170161387008599358048061608591216221925,170161387008598150450893962625955012326,170161387157173929478096770836324032231,170161387127454899856350289872584318696,2466254643222373994235138285290,3763492480381408751883483225836,32174472690159508332269,32174472685761461821166,27451601799733551111919,34535655966782998519536,33945143970446965808881,34535655962384952008434,29517817271173190393587,31583672463447323909876,29517817271175069605621,24795162540335207423734,29517817253581004349175,30108185147923906338552,309522645737445879256588025,31436639013189729230586,340930363327552033328275195,442483380261475680100228860,406215605402765844656955133,372364058473490014717517566,379621450313938522672111359,301051014243997462827769600,297422908529495076428685057,19554540751508868847430991642238733,1257898213499503969488221249294,3763491271455336935668464656143,3723878398533908715125376589584,3109856503562975099229216087826,30911660032861337989466484223647507,35049271596843900279592537636478740,236630168396478300677392952305434894101,696981374102595161235098419262847787507478,493256788495342665231179545,4278463442890525758129441546010,4090253029095270880087980482332,113023033117,475112864947218479671549727,475123491568991181428039457,489630601404366731524513571,282920816586768159362391845,282920816586768155604295462,282920816586783554941099815,282920816586768157751779112,282920816586768158288650025,282920816586801147127144234,2317687329479345213251196428075,2317687329479237126858528923436,2317694585100622496465085669165,2456355958758781233551977094958,34536232493501968686895,30255578934535570726704,34682797512225863114545,25680714368654209064756,23319495072034088427319,25680678313468911034170,32470161148247404027708,278084522940465881591717694,30506962616218127946426125511302976,2416735833167861145145346498369,2416739461273719756116578148166,4576066273292427080,20447046011897116604632826269278026,308312981777792936201658187,30831778316589461103425851427266382,3773396000105323926129932509007,155537688445777277235920120474265067345,696981374102832883205835612903788915728213,2416739461273719753907621896024,229723062631075843718979417,3733809719270985422684650348380,2436525944407211570107343937373,3733781919438559667073521164126,295012731564508993519984479,411048357058066173695500131,304675872664733013758582630,2535592580064181918812093325159,85080409565402373451361176314947870582,2535573237251068093545686015863,77103986340849304360926145442464538493,1137536431269122218452498237037195407227462534208561023,167497819305010603394005205443912572802,279811905220486822755186768686405525380,28883389355890008650011861386043272,24015403004543045831202720606363529,84416120135610192093977317069605347212,3723878398533656513547049148301,291384330143556117121474451,224883226236858984347606932,24015571418791378763220315990957974,696982703574019444042058530777271878262681,3763492480381300674281539542940,10385831797359241744817104956596126,4159633292952730481638818848671,279289906678997778231402402,2218658173474874466012257722275,14604939473534092629258219501264806,163513705180270131314024230653755334567,80427868072397680304756257846635306923,36306615475246240866221,82955771822,339717010757789053105086383,33649959783549092667313,286549955535098258517794739,37783490024808610930613,10304672454428764718536550725427126,5397330286194034046030184284904689299286597583,2535573237251068082550570000336,2535534551181992440460926033873,80426732138609165279380033112810233816,309522350535433726526889945,309522645737421678457888730,95841591259,2535534551182082530049686675420,2535534550886862565077272666077,3109858921414632362678089490398,9612937585880030404177053209725538007038655396531092529126,658856453806637001160085835856969646350311,18662045389796670932001409809129448,295011108088942715088805865,2218658173031143797527308804074,158193547872934926567741785543650713579,27585275530803593029029814809534445,696982703249649489134464017534816590241774,37045314008291889782768,5397357526731373475494443725714463767805501425,295012731672674566862413810,2069121502376488532262019579972065099390963,2416724951802412882353000194036,1328615238961551985236105982890215088201717,309522645467177112707244022,309522645467177110828195831,299849025210844260129284088,164178806342230369147424784305559052282,18554916986551500107475235410414062452868259835,2159163297520647770226830483453,144902403591351316127886677234905128958,298639509077468660983013375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1307621847840252377849764186512289445461995867452037402761119683470988338000325643590661589440870093766009515011536412918994827814368159257304299117689749616126118676210504501938875054577575106727924256212118372291120250063286500462157693378670087120374076258610031781654247597309844988405170695076822941402009396108141695578684346981173944618609188423840884739694959136363340278156932203868624286430512533644951246585966112193244745996496381652227259137219399639136206285410900351170993965266695165175350632001597525666357154075245470840527282123364503778531650768654346299613123146231326219468224566809829119762858546544563095044929956468743735919653358653694175938532990885548104154187607143788689671438907508071960902970128065851430883418615919267966171260270574566023339527466463774434770084410953795142269700224779583755457433830901180387255950591908731673942043080073844436793620775554031961700060104140543816937401482596883447944040814751350494090196579603886904790350048454148007705095913427263296600184025464408563083253034835570149482964987312460877238786041031417727792842005236944371694072573750408992928247812791152697606440586054701382168924618388594502059891137429275264747459380766075563531683547366646537185585673843600744228186868886127817902504922122240941480046013248626122810417269685244825749064277796115978141797572575847771195041090859192982967807686760540293647661929959989766587193702827184901606832509265254241879116438258656938568401200935981029443064261153931075576649890648296607994849265160047100730466261016749545793057047682655560169033519560024856196786716971764682786440861930163988787665880349240715925097960164475809285637990413817023955895486045485003838350587380104808527591944905451976023816077091221381538826894667246615127185883445097493123957658937057752439089443512487952760111345640964150348543679763989122482299344075186156984169263065319634636462583241905280787463418290817364975063563133092370856062987825393573592061908827423437280527912510193546040472327220967795595703906052558884037495598087590541054196004434400023604095749077775448187591001354427243281672610076086329329708677713904244393164627539743268276899316477520683465985825698114927836833677495824611490164746825991123841449529902527712719861484007672566523778452161185597379732536282935551010401628883703242973449538075852383396482227340407855792160506248238817465815232806687354659129898478988052037586255326563147210602609603865042228485158340901624108279827164248201664081296555220222246413176390276740378294633300758262326653433842337705279347514733566502613927328293413110571686134579027643550223845009266131785539948570528164671546589154212236089958523922713626356818176966333357895626037328084795278146530568132764369442589940922387326137893415060632849860338118547478926098045348470305759077627461668774825989458135367382824028146117951180450767061559880209488525797726382910664163615720539488540337298075397657498280711825184983964559897004620825278353859873655108432290818581274877521709222903995200520422542479713807622040079493076911123643557087485995153996443722904722024875635852043972819373641523101868136516372904812412445915993096986823590729912074757305637765603885164113020944093320316132281455013399427692399105536651159583488240154788550369709436632994016576720886160412939532809574307994526540417891737911364488353465555293545989636181842874955232047218807772766774501329530509762620020070018425894072661416926436460819083555021068411395321473418346184847755224004061548634669866850594676319569695094188457688466808246505559912272772777715903593845004556889903860347573399715064387766271426825936329082989267668420981412989957726550698843545466321281665588171320018241828333785731426067211115081237326518602893633253290504146750140074991742216388662233394095303727846863152132186442456101748478387747414756000870056717299335947415810931208353553237149770)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36455018197933184131072,298634195532309352269357058,34831632655242214121476,19311062657428357257328349210714120,35126023839124121133067,297428959638095568348848142,309522645467170511610945553,34831578502091494432792,3109856503562993133419739553822,11419370057883928557015418172918104929554276406,1328622551013761494998710298979745791877175,19554590269110882534122175406678073,270830230098947770155933755,210376412107980105617121341,2535573237251032055952574292030,58490900147502390790198005455315542079,736385646435851453441022134830014390995975022057889862,259947093583189105867268174,2476177510334664067738701996111,276876482852898333780484176,24015403004543931401038843736170577,309518217906306064357269587,3050424501049752422387882270804,256315296249730074923409493,3109856503120091105275994415196,3060338901548675894280029446237,290175255597023407560466535,1393962083753946968706122509025764141047918,34093618750726335111280,309522645232919560387010675,2535573237251068093545686474868,2535573237251032038360120008821,170161387157184803759436836566828195960,3050424501049698372593137066106,2218658173032098565047700037755,3050424501049698372587767832702,18243686561005654557808087485114705637470838915,170161873875573619103547278078744862857,3423140386208718987,3763488853161210035830299435152,2278081712620871291992487633041,2466267943767591010989392142483,17525824341162468728607610947969175,261155133526676654541414553,222466703393909317098971291,31288920883831541244061,233349840089919731243098270,298631686324746573507535007,2535609505025620494827547697312,170161387176977338606333118722205425829,10142413177601617588666006243123369,19473024793582356484039096432271531,309522645683402684265078963,631635859755516942799583184777927449518262,3050435381382074904257051631801,36749391391605303517422,305893801954896804196720883,32617194543530491060468,93544713900517412335776877817175634005987276235030,2515764992124333247398260121879,1604558906218305766707298181401,23909790886787887800602,2535609513438380704522493206811,2416735833167915194939288625436,3050387024349290319090063024414,305891440483358999166460191,36306507388855183974689,155537363828188413600327572470822215971,2099763938661282206735015780647,35049241881443712377145271124762920,275661652363574724636483881,170161387176995477069626962895728025901,36158428903343928516911,74445774203715786664649797383481401650,24014927624686742370886763183382842,3723878398533872664338930377020,459410703171492704633397566,2505882025615091047742397358400,19554610058014967276682158793433409,34387757689040325976386,25475914764209097524529881393635651,3723878398533602450560311927108,149555675508627120747522684244203807047,270822407382285270320554312,270830672082147016885281097,2535573237250959996159244411212,24339961177119318538453712347701582,37634835091749663351124,33797822254624552362339,276871759909884328860098916,22717170368644487329768272528843110,22717170333583424771511195684872552,3882326258719940343936451813739,37192960029470452228461,33945143977044304175476,3060255481682175350000681492853,2535592586410618575076537672056,2307798318193863333446559867257,307104349628698282792198523,281713661888771788001649021,37783417916627104866686,37783417958408547639679,2188930684470542962700757901697,309522645467177113512550786,19960278086147424687326398017053059,459410703171512495842435460,276876482798848542256013701,20041358196073042856597324762587526,276872497851709278186283400,459410703171527889005486475,20771653702080126085649225896305040,454574999820965605759787409,1267801730861713414372449493394,2931588307957733810748174934419,3525804362961725590651708678548,3367343204443599790203704844693,3050430545678850488933465334166,2971128636475674098945734386071,3050387024349236258299932615064,4090256657200985375872209494427,10304702164988674459868046803378588,10304702164989264179202262459261341,10385831803403870788840456084300192,1393966070788699087696407362373456757662113,10385831800987052239343518724792738,11419370053230332051832299592310996825998762403,10142205168611741242949953351459236,19960169089388443691848181800870309,85080896432375420415290347995272290726,85080734143412215417198796830121140647,277154422972770233947747054236986679720,490041835666744533217854950847330830721450,138859427645156520807110493202168964544589030629803,1248192555934793988723529972610682611881254232887861676,658865096222756300276205136945853451870638,1198451699891823006217954697649,696981374102595161235098419262841076457911,10884048715314325628350915348443376911242895803,295005647204103774530085308,309522350283243140362936765,2535607095586705494857716998590,28485195987986680095167,430393531643407235837731266,1267796893830737750308275659203,156867889997223168094144632985731604933,5709649635919088655512741982900857830319366599,309521760131528175302451657,1822466577016127052733388956106,281711742526668196734181835,308304569071606643158720972,37340209683300512244174,2535609513438380704520614158799,730416145005474574574114663943723623212258854901981651,308309291618191715114623446,299849023337186274900976087,309522645611292308568744408,309522350535486500937540058,309522350535400734466941403,276871169560024181851693532,2535609513880958484486842884573,85080409416844729344488270072202437088,19554590263066253201861859110429154,11419337375486687477512401919047351423740781037,275666375792860923899847151,308312981777786339131892208,291385954105731089848115699,2535592580064181927614629782004,19960089892662723320120210279309815,304684285785520993186750968,3050356800613450073411470664186,3050424501049698372592063324668,2535602259293131206179828703741,301050276284162521898820094,2535602251470738844647222157823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11196365144021591325375839131970528692289401342475517175465885856338337058478973720096094863473964124775261337121495325191716208157243897365782116501840929984012326035577925277980882938810028352248220470754794816309509095034546292938635566300259000784164203219056188113653373659790103468287261931026145981247187846192960477181689697552484241872615258117484816242125970316205362964081815777171838006740241092130813490386719640459169540539394280019696870190586228637139076295900009625960678870345122016061052763402378542014640727067414475204888238787922320984955281088422086982638701541659687556565344117036591211189800250025356317229134584064498085438183951588863298938988747802935845942220693311422642449226027633079362667490111502150513002942425973158877401382401886863576154258944233936553300430384706377154295687136317197685422934467108697866757861868443516501071109727757751416002177979825682575162175120515462404111744489724285996222876353153700927773122990423073579726365031322051726509052950076026662579886594560621888486236320999637928254342254800307106261239642480433826700886164233425318822580931914236037657484929342280952704976746607650843895659652913590288714716972643496858701502172586780117707622745600631131169555116434260981311575069069413379122385178979104214613262072266755389765544112808627887212890701908176346306349221341195492391423649996369410611640110220652534969923973440700224914330568674221829294066827162367640110857628662859893122736404978422892656574999924793461404318610623216856692726052461563760825310177792668678823384839200283667016600592593626383495517925556900678458486655704132527831464253135439319182092689175254427255091189065984903198959428626853283216168681197640117920721972110748182586565821518516275834230418338753490865469264236620680567009963991435634728256338474266032232989814546802612821017593012590123092746448484309024566299793273173656918733949378747038388933347852697518845936417875286014107723070379472256242538465968294551882033248628535430436535031288651935069654067451460997561570373905474038877190521236303342213415731810992177875099843594422764801545419995217059307961249790985987789530044757554864328709837259478292815228169823485190722943378708986759444781827049624023675218887757695701017688365461374015631801674796020121059237984709562915483238411789533768405231443571132518046151562886075382360128885835845790051272631972945384627576708212292581321741887340790147303290283914707451668578010982085133240606511168073486361658379434575331588045985826286288165111210391000260558693814761311152892014357976566541735869918351556111716712446729729072039591288142415930276616885593046107473924645802746361177261724691752437069518949622479771641878518496296727533638801649462701445111680559202622000827240883237386349585949162637603770591035872913364625549713113643183035555292026616641275115816703486418569389625839215549531525273025501435027569802839491159306796433713823006090573283237240882845403128159485387579818197930061347111927172822610333896797471614715413712638496434712852534257286216158436603316065150710230458754785612685930882105053813669569171657856660544153320265957413988797960349166367751008040733706745039496958544728503447661646907894203084291483646384767071894411358725171848967988129165900940075536975032941204024477906398035689124884826515733365306571823311646092642664512250052577769625180372554814181557362244509289490968255431329809500381106385552574399002527139618741399422475776273113635630466238675473534092205584016684984660162670359610188644006898240804178247783952104072464097547958414048522688855386823142396743479214604)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3842681952546502449131768652297,2535534551182082527852274131468,2535609505025620492630135153165,309522645521213707139392014,3763492480380958365525756191248,20040902579736923990031048924275219,309522350535468915193946644,2535602259293131190792571593241,1257898213499792219662293148187,2535592584786602453677386998300,2693850619857224027070871642658,309521759915375181712630308,301050571432061099081245222,3723878398533872686337485447720,3109815400085126236027799544364,3783299521305122741461758976561,295010370147117773816504886,2535592586705838537842411217463,75529913572210644176871559555465813811357001954272219939086910,3723878398533530359980925166143,1257893375287558382342231794247,155538175223607763400414897693747192395,233349692191672781339009614,1339503611224640976504080513083081382502992,28042221911050895467090,3783299521305104727055732286036,2436499347153718307328715694677,1393966072005812075745988682466633544770134,20365847024664450276893810565718721,284124281611710407660217028,849412585440368900802466848523251121005253,3921982652528405034947448808136,4011114335356952414740185752265,3852658010328423739553097851594,3892272091585555908349869826763,3931886162216246466022165586636,849415244220879029128342661379044401095374,6958513139126598181903083223097701277492257494,6958524029490594052434101684971610074817700568,766340220938508259406779406501453193765999985464058594,299840317266700586930938596,305886717522460378378937061,6958387899927501728364678680454292187407131367,3723877189608089100496201884393,297429254335577019732665066,411052931922660649335399147,309522645683327902709424878,2535609513881012426525422101231,309522645611279106643567346,156867484299476012066131989736880743155,2535573241531253212182023938804,1393966071681323180664251965582253780509433,297428959638095574791594746,37635645818847963882238,170161873875532513116779093466077176575,257527913670236370182447872,3773396000105017661556276896513,36601583168238294180614,1034566075889628501795970673167860230923019,1604554069186609504696944337676,188614861280543357048595213,304675872592813961407406863,1393966071680818090246858010136118039552793,1393966070950968268045935008809432984199962,270825949643542771864478492,1339498958034477301999706242413053505905437,2535573237251068093547833959198,296214868171627981108355871,24014927625895668190501392358089504,103687085675436715280618546214857745186,2535573237251068084749593453348,20203191565916973665208690579219247,36749301304219057398576,36749301304219057398577,128285350040489913333479120814241358652,3050424501049752415786249102141,15416453767772203485967539201745729,2307781390870665064049204208450,301050276284162521898296131,297422908529473087269970756,2069065681615862216261681366424210197324614,4107749086650344264,2228535091960331296396007842633,4107678717906166603,309521760167611957566513999,170161387127454900003960326240766665555,20771653640420629622718620347802455,275658109363592732242486104,112545796368651476070107927611857091663056260080475,1393966071762314178255905971975966344225628,1248202786580315679209051918441554124314705799506240349,3783299521305122723869572932447,86238588185802082461980683103909281828670297482117,6958491358395361057160304187082307336793105286,3763492480381156550302202995592,257528356446190115055903625,297423793973223808626893710,77833437353164268231032933561264686782339892519823,86984864205313975679571320406454341801501470546767892218848148,7577124933049690330977521042614313467802780501263033508774,1339504275108472125648408396882977426875303,9220415122702263013691304563491924081529207172095736488872,20771574415885483113035277601317803,170156843293236635968913598517569397681,3451291181372653761092152100755973658440476798219508436382557345293305,51428246223549516215227598691119174475079671490036927031976959]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1058813340391435226382664411143656977272514303744814726825811170681540274107865358723467988821894875872287993470252287070873904029664531179930860024322155692225134211647226963481851229285972465241581810424976595622386999285515934134576645251127306599087415122368169656001845620269012879607634710307277106773369261340515318727356066154948424922902817286986280505329514562251377185480666862834981675512559443510973324652651556746096560477415476988323910352369979490079108876476568768731864165327687478991371816835358637125689966253171147485700725597523152578615504190643007615533499406401306277040115217193480422956589567731347111283027265558037781484312622061395603394047641463599745252522272639921767922191769500572794485172310831275775520450955000389668754711097150331253906523680161731608454247263264368314318441567432430147932617847547592981935897846064935200071603498255937506218171475795445081577664389334045111107961979629416536816697801342993152518208302545756440035436637155670655615157939622566569288492558684725598515926046952201000757132501951998563984478445877766490834674496903701861379760803205188063159704265894489137648705505839771877987594467469070313522597880610516865224086093186213740185716335477498732049838178455593570703469839120450841097349300063409319415597568113076043875722088236585997503859981024993668300481728224794937179704741482666069963409377623492136199611556786721831541424449161717888114336467754385970380831867141331831181696787717742546317392894296096694110465580333489706014161942566425627263442445207429703775452561260210065955512363743410666855099282136383124769543035055963282573644654296755137869068911892554778639374242871509374913431484810505618813720353352713468561741273841722563407412473574481964705352002647674488126882839815664089672082745052905335572179534781822187155563565335293657605546432879678927682439086644483638037387381713038229861658053006880419254459418617984631345858211604926685063310818863752409644394843508398312412401765070153614023808959392095742866081792348795763342225954997856402360011192007920082645967170809066250558069976923813822107396322467973510984415563051895412463520829725732168545198691354016015719878476205239827863701650777420552639345810544911858386767377987785270809852468434765661833818029444075258544280607169273669971655250094961850825219003345296014769760247666604170862595989492453035212320813918439167965232266011560308638719325392376321903739069480941754009067986751874647185723236809042984134520748518603431261115048615472295090390093526509005005489530713347880167151343190691973416120019754875730754139378140575186701336302037516901911966439346232088596662363338187869767964203332129247808821181464033435472040968904307874996889959671633748931962494713418144414102037851157095068395290695213505775278852818814368251670780836401000870538228511013424554475684666420232897053644665081417583459554454762829445474152548720960017214690511777634634902245824735105361197211499825958203455645117651459474341358149769787586072370496219526930045203443516933053756853313870115265668487897653913290104130252845347212978578990809135068192323980419947665874520795264121680792722033480275098944716107996076409551320134829515179019075139791831696165215559894446097109321594177561009614277064722960741258620532415857802404147207472839472316060023245042222070)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37783526016212301489184,93546498188828968466839023507052034106564706968642,2535602251027890870688748020805,93181702658770405382848624351819680917133873488976,170161387127405333306999913157908898897,307100217558025772926379161,140910500516138316243015288225541137655,2535573237251068084749593453816,84045845298562189402021491944933712006918244803841,93546855033417257203232485104320643388398434460931,233350430385732287898363157,2535602251470738844647759029526,766334007638658292076918291850356515103849944592557416,2387027685648892163385697052010,155536227557630641782897517214531724651,256315297474860923352917356,309522645521220304209159533,31436512846421143692654,152368504221229941309698719303516429405370747921776,766340221161515711392085637916810376492483600523863409,309522645737428272843040114,28485069849815329580403,224886768570308230011299188,34831578539479455081845,499298908349729660140627318,309521760167592156693439863,170161874024146981902586506886037513592,2535592584786602458078922712441,461828407164722774384027002,19148862829525880379166502381561211,454574852247034997724980604,170161873984536521077053034848261645693,309513494891216874286916990,1267801733813949064304158614911,1881891329073755308344841184640,10142413177599551355144972179088769,10385792165142178875053005404939650,849412585440368863325766440485143089292675,84415795567515961472821514555293181316,217629671319171210909984133,1393962081968589779969775624883709890110854,20771653702081896955120884990748040,9817854989305323991041999526208906,1677063053379229767276344786160185313633676,1125483417096892657531374090242718250236005249701848462,2387028899740394648785576535439,170161387157184809810473302498896389523,1393946128717572046478816997463124100392343,20771574454571847228485156129973658,309519988901836724865344924,37487819466751491220894,11330128950171692096712643398042686018317854121,11419370058548542544940280217583952134946039246,3451281297297488173944664788935924699454372852022557731348705222469078,1393956762541538325805800227919602048181721,307102578254869650828961242,3424308186593878955521463411256272871896554795138789201362354508178931,27831144248819344825356441737180141204214912606137195078265125356425848319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 267963753084749572131510120326184829920496097646409931537767212250397618442617290837166162852692642022337664568672457750960943908370689802909989094296101552523338935749001900658351907459823527485450137706161026905272722608138493587915790438289664110777989871918397594122547399205685428845561474741596009373496130013411435550649315960856127432694672669513999419277709216171539816173642091552031469819068471027662585631007146118276921944007793571092812226831784752147389273434228329621316611162447108300801912579050035189969759907539989597188201863012704164179749655700869344887901553364840721772456496842157918509592562721674051737349418422460268844161712594141243298938378344332049380580420586627623211893577818822918901313693717695399432740933468848256215618746883237983003653326071229215708661234865853877117235559160795083241785731873607028561251475476174394055771812927835917428740298489386012197391286488134076785725250971253258292571451772020154454509455006927926748971862537516188773115134625320733071024061330574754073467306091227467484144741466719494262641153989883519586476684003827650901898787082219615764444704779318268854306105793940135640433225436122841430989674994075846105399332406624352360254302702920187932342144330985596130282294012123322691863959452628424780725880697028468396713012409185742602160521265884769715626438191855238695197051135001413907724718705099271183328145201725484730451005848184147998981908637893676453991039807774527593869064912880475189928565087890529623881984378870738469034523669147559865805951431758625015292582463702967651133780891210589569586119500654623358594435723527668330570441506820106211542074914510567105068286819883486517151811484437811845621830627959286102014937418934087447673531583927578897484488739900443674389104959498118885068698375228884682912054432005497549405330292022941042584267673891173303013563496293248099976805652314214418612816941335223782254892120209740692732757285159315938367578721516409749869071050241526238561529192034723629583182920461426465460577386411786585994690345959003083987183629922987881082964338138380231987476634538971074981486443374166154447354578821232899095457229616312401308324978213683650462869575510894863357297056239163395078798622042573347717513986816944887886845713998217276802435833713986662172917277694468364101992260115543107636120736931188678742834945765616644486470188269968819994065723529511433752140664107248048025248859751254433371658332732895659110721183261564399185923712327291486304506788448904289628170797997318475350433118160236363557706487978400412388679771409481184415602892793063627286411761332756395437405570831184318823965677312359647138902238062206048349506650058236317245857044372097463306990026475019264644482432676024181073114631489336907548223994729084298754761379943432793935866001370481588024243469938258884714578900545415985384888373100975265382789885460436027596828352826048897542812098850459383328708307540591451787685459406565711535189656416644837042202518855593593979612781502178196117977185816798059228011610061757224270506908748944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2535592580064145890018564515425,2535592580064181927614629717608,10884026937243897532069148304969246812118623894,188614860127613056348726979,307100217990371337154733779,170161873865671311404612815833606792963,256315298033210503748822790,849404609991016918944994226783648500360974,2476177510334555939558418130705,307103760846097399959529268,37488252021224001939255,1267801731894731082500184090454,301051014171944261736048511,307103759873319880445732737,290164629966042624360228739,1050916911331978334694749628193402205906820,93544713900517412335796699365504709578663163471751,309522350535431527503636360,309522350427358332196890506,20771653644047259471532742664923019,20771653687570064266812126936311694,25477222246514202538200337923614608,210375524880676382836041618,207957673241447123949758355,1393962083347793628182385538897252621100950,10142205174656370341023099225155480,276871759909884330202277785,34978125583383227967389,1990845768713845480738013849505,299849023751484437014292390,276875449258699078823487399,10884026937243897532080031589239174628882163626,2456268906358843221425735903168,421300393734270055367624244296439912243713642969915883247522162638,721434119711965845284107054228511420757702622216857567,259947093583189105867466720,24339961226686310358480019850045411,299836627539345953621157860,162184396411408589521477348556355545063,309521760131525973862295529,421299791034423743630854029125721074500782386417060182858977388522,2416686261896018120989047171051,224886768498103300341934061,92815345869614391166580439444587842927812330530799,2515764992124387290593788569584,10527198656584770488347143800810530831200036860,669752802087193458222727817180948126640127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4102756370348865902395030674843384127183614817058967059772532837075870033528547014851812360843412163813158567474683709277864151443584270691679712905179566995219455810692139233722568653795197546265785190617953690014853547306781417126683342143478281874978094594098599075320538097574649953505759257095028664701413991255792101266902510737817947528733154005049860221048367237449628521379335634680434965618304484382435700540116595517630156653177963915298538903725399837360761043619335327387693643984014515078502780723555918817735636564494005741211431557444372101462774661244082866012775769752958641788884057259070110833271644427631597582574814799404086428292164090793347296364718924847409776777841575459297813814840237979610588391464540650427484949268027473069190416165234153210613469803572824609111421935252919870299969408071791703041888540241901560978901673181171313194176854552134248591497050754999793325813554661165951613458429931935338519319649596312119678454084508408838676029748363220824358869800027730997226719775559817252679139905380377713854678176447276821201852372506202762941952727868905844862444055495497107020491026216497074319731150816463616755750522480666762319862270276938198397503983484962060797909643789571741365668392052787446625805778905278207284408809649430099267768984541051258322633175924161262266916597901114067437601422766509326338070016716710579042417191534468335832581990924448793615992186306015255349898683476693781686847874517383098894576407009190233924233585718208400462395703403259465037071976696738865218239845844047640715950202423417591054852609864465281540093571677359294841662139278680299940326636002559205239797488418247217175597946298966107632967675314351131859756360883775840083986583999065164760521823954316680132052309153004269444860718388282143094359969679851960465145170955038560638092081589514387317301572082837693002390360884597732654734414844379857527314741578940873726805403148832168180445905144325323628362548248627448666742195449585190445934734678129581544343107475837362914739448132609495547237524874803350233105680771489066016632887270690666325867626412067999888082784641552376391401836786593404877118196989127297559495381051452290907287245412085654635150921203113943144617487562267582532499815069978972504042008849920557093619569556377430545830768791943974336441429698781947707335719445120904247928840617519498916871356484622664097704268390722306046243948061562693539329642502944937180234995181080795225463334519134573383794381909797507483256214845708007588646146906500913829971237799367296605155194896748592895496287647413758329861128800853418419147236345827120800683534921325153341311142425661409631550749414790981182728234846963788899830477642117454391388392491097223649148428827609133352413052051805045915151091193852428015132236678068603012460877400222468217841207643213865256698634456698951217213957874293115261439416522230495229734668777972056978505561549061738549077617389367915249597883040675984990691383711267172230228877155615718868746046680076560599846145358900244374136508087304423482367180810018850797095718315726053734607843361838312691365822535378747273989100385411287090976847154578308308551721)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [81756933848534357692519516704634185728,15416473547005324375427447540623365,1225144806671166203793021338521451142981648,27451998048305802553363,6958322560395978844039867062324898015043790869,1238062155109366094078000539670,2535592580064181918811824891964,93547479481507398039365020717287425606234222831685,2535592584786602444881293977674,170161874024088945641483228468768188531,217629670166245304498530425,84415389364680805607074517873792264354,37634672962157171812516,162183016791570212783332261956053379237,93544713900517412335747170883157403223754900646137,270830672514492581113637115,3819448341754456317,10385831803403281015463050269534464,309522350535479910310226177,25475964284228668315058909844973826,2139403409131369572242070612227,10385831787681637027841510403778824,3723878398533872699523302992145,924942008295091019492295063761605515922660407019514135,373576821215865376798583064,270830672082138219718519065,304676758108448551817062684,10304702164989264179208858186852638,249913362983666026077726424609288661279,276877220794718876200479009,297423793991242609478183202,3723878398533656513543022618918,3733733552221550857218802592075,736385646435851453441022134830014390995975022058187084,20771574415885778351016849696008525,766340949771435613865779838589938240615406615126747485,85080734143383199721626390246577940831,10385831803403870842890248682514787,299844891680778949317241188,2069065681615862216261681366424210197326182,19960278077684647973476274214414695,308304569089632041884658024,2535602259293077156387230493033,3723877190198438969443599296875,309522645737386494085802348,2535534550886862549678203382125,2139393737577238715814478752110,279289906697023172663290229,1393966071032157365060455962383029627660668,3109856503562993133414639053182,30992789678531565876401078630066559,309521760167556972321352065,37783417923224175552899,259947536305046874896705924,696978715322273208254870365990496103868807,279290349400862145136535945,11419293798740119705718241772284043014897019280,20771574454571847336571547723540881,1355848463355920025909220346250006740281747,766340952447552261608279695165755379734471138031315358,16772011610451488073078474793501454906436495776,309521760077513567076329890,3763488853013203726672420579749,19960000754931576289883107172821417,85080734143383199721572292067951684010,379621450331966111025310126,680636520592132038016979820284234238831024,51428221643740215670630455634106619893523026981147155199044090,3451202313078785789925637772461091184887552875118987874500559296670207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 338363598780523448925331012903420362497266024853472431549734134429118792609107810771243457722765315534680087112726902104420496382166189251711329325310855994139769214310197115976607873246509454406938631102363993451003158400297745609441349052886382849493657234809802302458324261370850380861718949871191371937854631886385329524891308659576240128664866755815807638159703744473675504628103404880825988128696059178380554354947315132973459124362337053423880867335767060265188805376028740519830340762405880481282484712302511257129482032671753628058564132659333125095846335746919874737598176596855944480001506368356793640809960593395843032551555507114306980535926816989368115861412320998596122440524698808448126303881732090932029893252357116500458424874743570581835824699376996890939288747708911786938436159338026656733963874664773022234019254718070360364766018489324200006857775976963139273575304231161991531115145763240763041800252432083275088624471089112745468024141416952322520736257207276070002830964634599496275739513392452756094628923996535467079174102279269450755845901966773733620241829494838903311268874019537953186088844726074043014433139814319375300226033118488869795992064425637985610654027993092106449105840628636517149265537171555023660807485479365353265954554327885649467694670916843436344449877864722781578733661497682749921585238838124072172961578604413358575098651180834019749807323459174652514034938421048472848914718486031353489728673752777003494207488870384689631668167348665964666716001469393227935889200776421374112770105565656444151692010663122743314336555982675102733012794295402250727619678680232172622502096464073817536514378043123696659724635518143076982161721055614722090769085828784076357396502462185700828896138223285110707234367139249791939575105734100378185305857872593004005719075445210407105349847374367233124147419348864290307100212389594012799214340943638425709398206735234315831482088208001164293756489168197141437528847558182148031350066084999029482197075255136872600534927077833305322008246799341926803911755856014171268586622293691465140906369406516212822223543366810307222423385017518838314975131862481514541183388051833121368388370027843023989037013280479374231714339203442225259226938208523358734777826974847036979205690758625768606061533923820409533869996132470495069274268485815815420417471910650883099576890120334654068367708522833691032733974536680433081496177328536643512492441386632782292999948137018399840194615567887342761974201727219051340182055940548747994841767138167276810378585819566189261477327351459888709647441390571746315874467919673660753731358065719403596234297653395522954782548893212475284498772811915639009044173683779681037179133592332709083559827979457397447451297054956111149729743884219547549807403754724824181204336971143111774397879288296974636076198152888528767745629451436420642107239357979008062355631605596078528948941091097258861312025754929298167279854177553361769860695111501543497894635923892300021111586304115345519833103199828907098549080021528420668186236811013176457871798575906430072322878413676619087369293949303547441797916977221631097726462363771938764386533336668706471366421135832)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421299990822787448727401802216138783579568235147931059687812639285,93544713900517412335747170883157403195167598324278,3050435389646270299072333752887,309522350535433719815776824,3723874771756197669655498500665,83086567423132294767704166791327033918,3109852876785516261938224769600,372367009952535209028397634,19148456740462296870959048230316612,218839925989115193715468871,291386101679529702525381192,291379607488867034270149193,766340221161515711392085637910763975714196310534793804,479966572536162898684291665,33647816052534278269523,170156843342767539266461802919688546900,170160738060650326441718982474143246933,19148862829523371567885277998230102,18580598803670650117303511710313047,170160737614933877809180606916633438808,170160737614936296251547992097916070489,103687086180544057488402615574175853146,1393956762541558138892534027919796321790557,304684285785520993182591583,3109777922941762106782305299042,2535592584786602442682270526051,295009336624980509334481510,12657233855728945638843095019825767,479966573761269555174189672,489637980318186588571839081,478757648013721317204175466,470295167276418912981232236,475130870554877429680056941,849425214323085243868716477326444576254576,2270467642266004383736771203304027472145010,1173454295151523350100478523366777042496066814380747380,12657273474646496345280767196277365,103688059746094045972994596294829058678,16771009819163272642066685000661049041134201464,103690088234701664036984491982849976954,103689601397445212166333037499316841084,103688871290144790111236274634217106045,103687086091419629838320589221134477950,13782709960566327266280276266940394693213432448,152215023827184312238058231641702214273,849427873428420957952057017859369429248642,12657273481902561029092044146879107,3109834742898240070094595467909,1257893368645937798705734527623,231612120100759110636194332198863641893211797556468243472377581305345017260686,441280947605667812788284047,103688871270337749187594351446072371856,170159439540719244102201392509257394834,2535609512109944928430023748243,170161387127416214229726304976885394068,304685907693658659294685846,37783526058001260554904,299846662640337997878143642,276877220668611490638080672,6277844108440127772964232014859242020478552731068543150807,3050356800613450082207563688666,10385792165142769621223325504940763,279812878904908067903166835543838960350,309522350427393520863947487,2535602258554342601146195552993,103688384165634261921698070579078376163,3925393978841785807466319765813920349960055525,4576211425201859304,170161387127454904431178848954672360174,37783454024602115386099,143572851384055723412567124454508997366,170161387127416214230014535353037105921,309520579431856258723261189,10142234890049179077453326530685702,2387027691404276312178948975373,34093060229597429738254,37783489987423336540943,302267762221753456221334288,276876482852898336198142737,1238086333625758402057611094803,10304612958345951031786379854621463,88065688441401415946831098209633735374479695948568,39881383658228796870613430416479365920,57004273527321197655259064727466291431526605138732,2387028900330852615120488770349,93547211562161029392378130639611159832523335936821,34387865828215995050806,309521759789248006552529720,20771713137714434443760165620427580,10304662544862787635142154567592766,170156843342766330045494283111161015103,128285918037106216363040850162427177793,1393956765706000319089577135050884060687174,10142403199118309083605799151840072,19554560545250426999258214369733449,57004273538212893556938248112494554202790798699339,309522645683327904588475212,36602375933722696133454,1524568695273015048950920817149911361006418,421300193136898374884492161717925089117225242336265948324736936790,270822407868786166303959897,18499657307960841639601579058703195,19311171596153290128352622249683806,309521760077517965122775904,309521760077478384851757922,20771574415885483113035278138190691,280504588423245939216591717,33945864616753132088168,2416724952392762755712671165292,20041199720407857851492659761130354,309520579377813059704204148,276870726549887653323352954,36750364191107796839292,36454369571815103015806,1344956104625837779762912790465413729102728,305893801954967168909978512,309521760077504773130824593,51428246217545665883418594543346047175433560399719506079656919,3050435381382128947448821459929,34536232493501968690138,588077058089850242918679794960739932810204,2466254643222392008638748044253,218839925862992413916539871,20771693319792293485995134670482403,2119595159429536043406776478692,20771653705711035615165629460261865,309522350283216752083872746,291386101481371318921079788,20771713114738202863018914209475565,2278081712621916259053338504174,305895277352188707668372463,301058098604442262080203761,170161387157184810844229622544076778483,309522645683385090199989237,2317700629729882789373604146166,2971186667128732985179490135031,282921554762881437937839096,2505873561068372577624974568441,745384844730339966626131676129392414696367711120174075,20771653705709708188244234717768701,2466254644403037800095841922046,3109815400085126236027799710719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3055547994023466500815340428669103836080630661271771294308501655296832491721696704363448513706537413724180386956187945013310173537622347232606479502023427411309433908160197250852625741064306139512944635454130721686793986208803411581517413161741526915066308185484935100536859100377988351879628673989376482584525118674793752589516708554400888465114091585931200076467722321484534332543733373067397677233776268423265392267861086255759458339058816919387898037491719399952360841000253365468034449661176024788480400741519526876153502639744380719144812107740229248935539292694417734883157323103217565950423938662071971968149824353975003418796159057579324005890834992368141928982747974486302165419882610696693646814569561253494732628760232846718809701477971986501742499636641735603237691189475117759099840685389471573450671545189190979408366816895398356077051707476153930873892803047556169060790146913670636758016619406948335513739328795672134687854498318692381541183154648736478776704611382315338364881684930422753852989590034201152380089044901928133336606219339517400690638653167485917664753504586180705932218998835308589023760393592347430713740554387911969139105026322546975055784821395708405479582128739934676651961132222955495590574175292168138263213780345248229226985416551171883527697441251640706606169513256280104661437180254148090271176183836584883817179908005290012915678821755294770049731483493724934463373286771340153022778355630000231926871462760774467423703983216032570551228800725067372318288981831317136884223085355290663935569217846758793404984883394867610029281403651284017573486155198511395752938647446326691103564328493866452010317608839826503564732985859593516806092521962930025770428932013075737208829887911679575252595431160364141248970957171713319651290581613488559355836800600566401953584448337273352136706676214255136315674557989492349425822189997902969893780433002592934190777571766621816335985634612618562459375992845708991800172840699634856114355874795502950138153184669725389229272907433726764179819187181702430729229964503885820654516630783942700984555274869753586144089823412457917327161207361768487972698090150960654800741317145903420249259402267506230053783511869070524430780418097572463447344613063214680804001820276031114383271960437190577678640998007359144438988467521377989520045399966363042125763432833882249368661021997344549954723654289624367329673374684569764644450269931314667549172666584325539420373518311552803222528346828866338512789969190788743143384914288617106725032543071548154740831279107025122716684560497350758631794035824786837875387497974450003857495467454562298861656797640546023617554072188086824493996096270552827849989215174813862668826143735376985840501930641122832821485765240888239002342420198334925082420772907551203812732365852886298851555227863910123517694726154075828221440965025712698352136921642579490835225922388642227953952206315694678771710309759341196641673151785503239651608100731543467732270035483992875650685566155860813414112960123574557054366727217368312283670149928916273390807849952917773890382583966255007038349296001346484468589507222241796553699408828872951012567739668932245967504269706363690795093178839210177030571671941985620531013903171745059059482946889383309087483120453569521411754598182148496199195825980928281069607754861316587586846267095978311372250254909569384829202552616818935632960422427431709271101250890680700215660153493451199234823363045820908209262117956942292281436481538638020)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [7356445567856468123871510742762108511959329694807864552451,253228319048638126180440218127293557769,10750244246118282175332814375644595147787611154,162185370066125327062785774926550674454,301056475002605855333821466,19554471391804572695708851207875618,270832296386490006026202147,291386101679666072031996965,25680461931753281727527,224883225083919885407235112,297423793991242603572079658,142243623358560248810873868193979313196,278086146560290297763212336,7577124933049690336435332734809900239622367697683599993913,22068024277871707647563658317737019,80425190358527951183482864509378931774,466979008825040026012442411205946573940353021818842191,27009258244327043116117,276876482798848541182438486,162184477570773288781391427703577390168,6958442360394116367413761565264356238362029152,17282524589036943210170887628008549,2109668666425429129693687065702,421298986486509786858479523149634851855761493186777727833341832296,90989450159184009967293421639889728844863602830447,2270467642266004426048732113897487548066941,9318039867473340079527089778084616474533672056688593742974,466979008735815265816392018406339222854730006821481600,265995560126506518563171457,1350391976591284794315320665085821542345859,256315298033360053704993925,2268133457181772439619415977097,13471261718412845546559947063283918494025329832,1393964077190173592419281090378414227860657,766338759660052608384263233187040004676651127952780538,19554540751509311605317557690445051,145067240395663556994793901405203700702591500987647,3763492480381408793662777601281,6277823156352654997139996646803730950766195903616959524099,309522645737428285728435465,20771693319792293269822352556698893,20771653702080126247838192015125774,37340732067856633441551,20771653705711035777295216045600016,20771693316162416307598725928070492,766340221518588974749603167383090837221547100643143024,85080896432400813465997033741669412305,1383075040069301583723631942694558108364248,6277847119135686185768649141223628575549669609664810986985,2069085621009909281962577795348370920713708,6277847119135686185768649141223628575549669625057973775858,209398156255094489723833016405552765723823556133337116475295170063642067580420755983019519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 162840831450057897999925056758167770425977345488642319751643939503639507636021473987401436417340947026417141685094084733901523518355762154316073660699855049111347121104803155364604204060008627095484247226208652316420974504699974590595234879596831965094187357273644926173560273667625950174092540382160218322753407112839027279023025026456873522569131696391105309810299782105555237070472382987312590229928957204500616657296095718276566034166027168391243203075507934906034345284291870800873481419915765130996540036915365255413556215286551737367111313642905878083221293782684794509183654472942961130854072658074068156195936585252351781374593138186468868272628082571027337925843865495605944523077893157617111500245720963813856538069922396295901909941366384095288152064127288659544955689885758432695238841817417172055428015283544999435049083927618350062920093814975875632083984541675331714397188594107600789855478823595665858713292656725739443650379345560234610222850992506181181212094049584444505900609280182031141621366021090920583498060121092774542799562616110397149294662653679621152074134518524554683275192779926066724234360078518214419961013505197288591747686223795478118595426477611199697569058797249227438770307633949760152154174720242651645685397600673072751046542614376600371186123704966313433319019779330185986206036331703081583094530479642949008843737435426129123447246585035984496104800895647510365977882236582468399288178541361764859017479040577470100797609466119244440350551537120245469393857636944635399926103574154957461274828119046424132696689873319345891551988527671579289833285285268623790428286684571103133585940826011380193401913769141849405002837696736096792881524554048393924570710717838915739316214826451420770149057354852254410310849830907329081152046862174525647571624125400171165128405678225341197017947613697109177282834166068532923011329518272558278041036500708051600801357630352091290711530178893025429663004697572956608829894262953432907148132188011189449344140442730728874898493859254184069216732781781156058072072964796142358533527199167278178888594678770783142393331619987693164963960031844506659641051150135450989307519751787214058643622302078882023131331095353938424406257997712862378174828819122544506611552604765497557866209449168493192858491114003500048634268217009057609604810004418806496928070259775465045081415008385988798332457293422808522166415292173458299093415042052848389682867439275368484498920102953165429822808961222450820684841790310175678108044792047068623327264804374836627806570747314267760716624728213288197166042410363668289512230662881976037101844273678178441711260046454223022995122607551743170624226667683895561202932698545558152006414003215452607142593459267523544521975874288044575918809375196458418700599621096434234193805068596492084478552435414962268750006733357063553793641477229739086332433937103464883983258045637909536060953196459004593242101730228042872085546147389400375246359345597369165500618557636011809478551285444499050257905479521453036912096995555473952029449174611356802175376834735522)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10142353740759858429859604718562872,6277823156352654997139997620478272855444000427608927776343,93547211872543747618306571560782624442281500749576,257527913382010391804915519,2109704938332592719011907383107,170161873905260001530004118690704797632,51427927389630592653701204948097999835458926216548123853860860,170161711735163219262189078864110432253,18661797760679728178846231757205503]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 36360575632931269068123168914407866631499904108760373362904882344622975334801484603256690003840327046079026933355152050518330833335270201662832165516999959584017525200296980225303549611492593280512767684452914893925529158318772743349408439433976727978768507538129375805969635131595376956155932497878809823988712875133718094775354680074257303452701597708159371467435523434333592508926552287635153207664017100820156824227354169271001756841446107920516637636333030916242662650759422491404108581659094863474536977339169761841315757375011180002272904953660826184769894751243844145162968890737136209194562084102176802157075605091562819592373898511539680295605810939808945746986680164094632802474616491998611405341502526744191169008787116123848903517659010131506733450595161828913006678946962650815798174133206622309513336128949232144604895500079702790538270171722268112816615971738792149944917608617721199610439313504043438637879984375693850733979471076975422235159422884442883598938929012252316762855739446537913211586998350531213835703060433009416296712704402385806845684738137170209328440348782688494679012038212600548268422826920726431047804619909598448612348635432408986694582854500890066891855213873691834423093669557970843427467369172194102834694063834937764063836160875651062521720916010109979403522075588440555738338027313985155413393843458427957660782051950320513211247617474218719918812240123998492956890215179013434673414230984141001263733899714695742430045941929046816836231121950987431543505982458686466933093656384389551759304260069889665285265791985363273469752849929221493249967861443461153636793432024521379632106428266866613048943568668624122503770059110716812610793309289080201398177416055004542160025778142122169596330942091766409333097581130437638227051565279819130478823874757518807290074674589810732962891323820680206077996869828534799666384655021602350878601240553584501885312801824001631244545951242582497368799833609751959933108467768604877581752717869241614522461691768932798040510775605010534888889695868699610794184695273541112604611985625747891530543950361321027854437056921493305263938477990968733977554446662911145147553522924849373498545327281802776586911662637466195032149956974434559663317229123555735015541987099219752289884925301654756194667482996724459834376028643715831118335232112773800510932636125068843762674882183824065059224987687928549949331352833158265625889026269369660153457857648115238534691867604435690663061226757536475102777673195635917647612755151867435535093401402248200870166487475448796475880671190002981634379461544704749703037266911190602883678654178367831991544944416913527782976275909987997219621775871098018728754847251540652726111847602129604082118056365074957229127655599201859202168924191349933743129488193892549103841729261434311843292802136338500181334661814792532188255657735147548652770096034411370216085392925)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2268139502401166323123995160579,11419337354883247874847090308278012629232791559,252695751770303437095186444,20771544757314843635095898770255885,20771544757311301860233746536345614,20771544757314844211556651073679376,286549216494302620199825425,233348806585724273339281426,233348806928094620296294419,308311357329262189065678868,308311358410126099634597909,281713809678897149322866710,93547390017165154835732496091159660652167535931415,281713514026588811704545305,252695752580975559277686810,272039155990619984778637339,233348806585796859360325662,170159439540721662544136432144566071334,170160494651914733626291090148775833639,170156843342767535871918523028427649066,153541249957013572876465306578101088299,2287990063621260684822225760303,170159439540713198144937763666735804466,20771693319791407375676471205834805,286547593180824133759283256,170156843303152247902648182816941944890,286549217611292103064563774,20771693290770251603052866655105090,766318296273038641855414468667483556008813392613486659,6277772272711649684423996467312628952498912888077188739141,170159439540721661953840621785860419656,281713514260775992327811147,19148862829529275030442629040845066,166173459632335415518498164853682614557,275658109219477544166633762,3109858921414632362676747088163,10385831779219303918521697246163236,18580935525779334989997342729711909,218839483141150066235814182,372367600248352166950613287,2535607090125460255773159207208,11419353709704913482348054534522872861756895533,170159439808148143838958314829701329199,1393952113407975449334380477521856041988403,103689844855712913073706561717306011956,18580846423110282905051736008700216,16227809574250410112454148848759097,924942008428917273408476890376979828643995419944038725,170160494651914740857973310171990864198,18580846423115005415671783962325319,20771544757306579133366147799200074,20771693296814880701126012528636262,24016026926322993236813859441390063,85080409565396324542186084122765832690,170156843342767535281568742060214596083,93544713900517412335806602885376036575912703963636,6277772283674250161570828334678024936532743564012808974837,93544713900517412335747167254609615516091332571638,6277772283674250047232629816964233397342131708606114836983,421287938713895720338772577750410308536559039875240979066681963000,6277802213400504124047192429458453742993968701839495803385,51427240792717265232408572939379229414083437516187921434948090,11419032458559254435516011627183277756866507259,766329624471916239843731736845733874180372548079727100,76737569457486552645609311655028180901372676159501501574558205,91354825628433684775524747134458750746598843494911]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 522043916886501665880210425063057117904437549386068728129876130588300516920181601807020795960328631660182755556781137015865519083618470799933721846592185805933168034132460926011203225900455731440899320647286951430298302499088648912849925819834933716578918746399370348738414146398005645097569306887441257278415023634024344054658132821594896671002702896469404494424314225215179573359552351857494003190014944330658968946507917624763823256902157311010048775971860130328612853445781912292501455196305965299218785296476678510885594973714367624579662914380027974177088453963878730511158307978438468558925364990584606499226337771450956915148606269832826450901759041850322141331437137292949499652984755492593423201582053359853367068658977424997044790938660830721038368046849251476349367288813093786787749847663944660616056703373993356554990612937700116973988714626507212854088601058213243389009002638649670512462176909581328960901360671156843235283720227349851280071761470758986767079189051610015054629510357777457028237393524028342713910175843492422112591592227916359908690516989479941266844384694987011702060728412601764346522453330225644940680396685634056287493687038239295241850941228309372437784090282658249493228904367133112382325261636249458786930105821142828466134317268580727768578098580580203670142375069126930265585689511928171737258241311342326807106579906040724594415961940412431654825610897729703641078012816981347780649065246780138198535613272226279742043464590121770124370334938019945996610302099813859175049413990177840523713078197137371677381250789931202044173345828169123223798264629693878556054230806935364466460059358887684452548676489147104829570923385490110029604005073993002081611237918419231043633904812932814068312395015857795846530205081542929146377654493703035030586990805212190945440419648250882116460760037525427544304757996373496898907070933742022987798270166681337806389271623682004701551407063775921186616785942671485392614107556959643334601371187032800953644555259411719824442093604879577197467228704669600401816960254901566544927644331086897449263639755265716009429914178563646135100887980794504573485229482425572440873651293889391131716211069255927568088104211130339549119656618694630721542004111832440761310945622574347251516387161995942296011239939521755386036974542526119202293729938169591706724143478039443229136401796079068278105387312750287727809082639577768066349344732676543546971991404288156298977316386784598734445337392315361103387017086757137854031130235801317686026405216131999515952138863299157709236443683237580390161491170636362608121979660688713085296437563791437060732390239483892239108764134354593246558272321290477280181683613801153476922991098556407071732782105340855880134001574114233807141406850299590131790326063787512093319240531441216178998989815837753913854556015532721472933920635152446586095854130537845667146354385273408605499829099338227968415914454765363659751243764393095701185617735384165714074781631172121688018581141182078818601058983087320254417219891857475711100151527046500900695363881424022822778484616265628131805008977950948670748121187360492905199639504399521909098224172364864018567183499629203077072136207918475212763733310283790978809641568866777573061242118014375533548510510077849488817949013019486370293346272424682587587725292882147073598166124675351584750)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3050435381234500951667375223299,305890849016480795949150724,11419032458559254435516011627327549078546297349,93544713900517412335747167249885771722801537757703,31436639010990706176520,1393946128717572046479997535016438473830923,17363723554511749122388139256459788,2270467642266024266940169181017627907994127,57004228925830801810977164915758537656037056328208,1644441127735943058672994666559974536589841,36454063267658760860184,233350873107546067600028189,288959099140122840602128930,766318296273038641854440794129205655699148891048784437,766318296273038641854440794111064537209194965246030390,766318296273038641854440794129205656275706400375452216,766318296273038641854440794129205655699175279327851065,766318296273038641854440794129205656311743993487438394,766318296273038641854440794111061290113821845381231163,766318296273038641854440794111062175701652569368015420,766318296273038641854440794111069554399293051257795133,766318296273038641854440794111063946589083648169456191,766318296273038641854440794111061290113821845918298688,3451190793542450181108221873391831769386056333909251463386058552390210,421287938664849875623562240403611238131905448164300719279286661700,76737569292849854389682761488276020734054244781811897522336325,28272154980699751883638553586825853183051375719572329795792029594317009479,63078595916648437047576083703376138601727512428005103407575625,231605493601892367430767030983277656922612206585573016151229993176560825152075,3451190793542450181108221873353710171835242261461929127575543947506252,447628666341693342523234572030647388924862935587074823104779203149,279557612579439327766597969551122478426994365662924342242806274624912465211983,28272154980699751883638553586825853181721822957607062012929780457050223184,86780932069468543611820024565408286988933991551395580238148194,170159439540713198292511716260170314339,20771623972177255674490488489915005,3090490883059096515831693214942846162355772647286237757527873201558999878104298118,20771663601969235529140258539975309,20771386245370815328496217203028649,1328608592983862040797475369807377737855661,5615737199520536330048641059644677886996627086210900046522,51428197111838940403393965193655924818815857575521571283284671,6277772279288630081646440918991055867037218714875406987972,89892877894520406763421149877483038501810318750412,1393948789769761563179843128349501917377249,1393950783612002820096224377250704224301796,11419321047917522286947723676576596881209963244,93546721190835104077874255509784920690414404383477,93544713900517412335747167251952725791181967864670,11419032458559254435516011627327549078546297704,93544713900517412335747167251952725775788805075887,35122795006612439993761523302965287319042423453191945768066569066271248307435561143828242132636360696161506566129214542459903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7560246107519117000754199829410445885884457407361036076007118155686466907649157164771282910535496471177463891744698143895278103551523380153145346369654549721434216779570785363150483401352814631231883607452007841361833378935052528650052377690283052147495263634214042684820292148106504150372507106163633812073796875146350842951190078500412879179848764792290767087754751186618487039426662608267219133011284571649461120004418989844992394093999961336897607449580675939266814208339528265560882677001826398794999630180534192860482812936972837389786752143418629196504977702423530891320602020206218562923298582052784860275944328900186313178975813592612965351613086436287308312787829699667488441413621731045885548586869390575073568458758167868868578739069250859627076950724949955045347428493749742885002398759480745249170353666038182524891329725515338996198941043793260177316387925014808610619479824828093200435273486678508108198883369651312428919583292292668702150924110530419684443961875437803599256646501965819019892748214922281039449364885702005350827717517989554027402175890557804509092184666077239521558037977652200221778249657240327292426521385735298460559919166408707023165994141350456926312478266812547297745307415452959501205179396440982797689615342283293652502607250851920244549432046434116904208947625056464332132447368803804347836517572776223349334220831728007832466377168144322832740014957472329716021806427818106163625058899543856757443253133335537085836290863235690585673523604385101248951473575989012582740938967854392307330408694005425820548096679378982302812279243410141068738414489177094838075551569326449890028062606225661926820556219351621839996791793962497019932192520925183482324550258700522548245714453614923445131690003117560601287496101948071692313950354680841345076532733667204915406459827638557152574342646791214035835447851314524324892585623428168914350089230958949571765487482806686519312900867870643783750617038722145043968036861111863946342759395622955882383188052093035014184200155238812484107819849562344302886403369069677297416505705661791681158680523179552261004330332160920352083321749072374704472049294221710992054149654526248074468404335996485022870928715530379731132525788330250896051247290474575081694741595970854673968272691957986772889544551733076618876393470643239766252639359307946841938087906336757339409316579209002836940487959526036555789182651446549618639208326817821965700515531836531369208985492354044488736894599551383482322135378256838688298975331223585950026316466718450663096244315272151412296997536992854897425422595525115131408377495251341954198296524592839321085356908863650621686655791523069704870501078072318053339258827913571025988826463429557650960676675368949609916798372988938185994193311465842857196318824138766819359472960325437213772183988882453352102309917977479476814932905253535827840085241185349271526484569769981140686136912699450541074249220544362734998230971446832829585145631464080706431129694368675916491504997307977802386894955790204526325249278532090774498707290852863684138528061759193235085851951841071159013485028326571277335491387910781247946604689457378551116368925251028058353350188127257588167222170069423027443981817460472621652196334741926991019689076)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393924860663971488710450638083896210503049]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 394 s18 13312 (Replay.Compact.unpack 394 13312 71799957726923538105532355871847315642206692129568159480386531654981340210643966484935947637006787726623353759080460632442074870097960292173648762066891882585159113828908261345125096964822971441988190398979207331363820112772132248894964890317340963591722017962558375331252053507245680266682888194046078687384695449863532867673382198612508019961406422532412589052664209696546789110602037998458590314962189184772236605601274243599174060845574296824739811552228495930851770722238939614687842416613381057859951297924396241469213092205835277376419570352732399246701096373739035926509807498405409026586347413587931563589246420983440593098138898372733521714866119401032140583929800348507821762129653199215904156664679088618050064842229597722572575499363789058659723013171212375555384201981263701608857280737083050365631344794655396390120535077448695616962119136395298983546868257705406009689883267543646611677789705489248252767171473592262835479653592159549144358591309252289700115235394372030215432093618180247604613488619165560505013616175805348694885263988159417640952744227730783098994379047199519700230079102141141313449675021851998132481362873852308207965707616197552478697753954881165131182030500415042246856208191955947832045129468154658718742957565490848221263999556416265672808395409540869318591921456352794037044702879267396242950738799034229141487881512817660909561289747644497256001743776358122092496717381423601539688739413249885103324280026419885166468379787710200829994536886068309384922323357711056962293295342858259288935331166661928046690454034599976972461820802947190172471477263709519558247601560659037921032626040285352255758067287887776254053772687901745108383169534665888710241071481555861511788683942102549381314411921924131201452558336039868952409955788178409078441640861274387230441574814705653708319094435789026000691378158964376860683834398655590660735390789943217923673121662215165086151652225968264538068919110332830124984592542908992138651710494462624460041965294755729472395605660049092503779511534488587838954503401462830297886140826243613465684584501314100471053400952049715143632706493793059936)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935527435021789104296130090582260267876352 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13705
  rw [show get s19 13705 = 115792089237316195436627847391101043935527435021789104296130090582260267876352 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935527435021789104296130090582260267876352 : Nat).testBit i → i=28 ∨ i=41 ∨ i=112 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935527435021789104296130090582260267876352 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935527435021789104296130090582260267876352 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935527435021789104296130090582260267876352 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=112 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
