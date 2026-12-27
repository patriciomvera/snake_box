import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 90719172731011)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 44531361882121)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 83023128322179) (leaf 116008477155459))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657363))) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 119307280507017) (leaf 119309428007049))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 50031738724379))) (.fork (leaf 32437673615379) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (.fork (leaf 120407194837147) (leaf 8043618172539877081226))) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386137229) (leaf 6936696433977169445004))) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 88521357582479) (.fork (leaf 87421577519247) (leaf 122606218043535))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 100616656707747))) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (leaf 8486285992611741450374) (.fork (leaf 92919941079177) (leaf 128104984289447)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 131403519221931) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878437923)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 1499191) (.fork (leaf 101717107957911) (leaf 7010591510958326464662))) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 66524279119897) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (leaf 106115288604825) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (leaf 1548349) (.fork (leaf 33539064504365) (leaf 68723570860085)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 139100905971869))) (.fork (leaf 1564735) (.fork (leaf 34638576082975) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (leaf 140200551833759) (.fork (leaf 96718788228420168508112928) (leaf 141300197744829)))))) (.fork (.fork (.fork (.fork (leaf 141300197744817) (.fork (leaf 141300197728433) (leaf 7121298999747529801888))) (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 125908377215173)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 70) (leaf 198))) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503843527)))) (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 48933166964805) (leaf 57730333745223)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 52232104534087) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 1744981) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 9150562459341049888920))) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057741) (leaf 68725718491165))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890977949) (leaf 139103053766869)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 1826911) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 123710025195679))) (.fork (leaf 123710025162911) (.fork (leaf 1843297) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 141302345441489))) (.fork (leaf 8302034753247350751392) (.fork (leaf 1859683) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443))) (.fork (leaf 63229100056611) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644005) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 128108608659625) (leaf 136904835915945))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 9150666052578913616040))) (.fork (leaf 1925227) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 68726792233005) (.fork (leaf 139104127639781) (leaf 139104127590605)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (leaf 132507192058031) (.fork (leaf 131407411994799) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 1974385) (leaf 62129856913457))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419314353) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 16577896691) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (.fork (leaf 136905641320677) (leaf 139104664576181))) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538359) (leaf 140204310421687))) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 2072701))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 9408965512754617893054)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70926889590897)))) (.fork (.fork (leaf 141304359002305) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 3195139))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3326221))) (.fork (leaf 3277077) (.fork (leaf 3326229) (leaf 3326231)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3244315) (leaf 3277083))) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3522863))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3473723))) (.fork (leaf 3522875) (.fork (leaf 3244351) (leaf 3350935)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3342667) (.fork (leaf 3178841) (leaf 3342685))))) (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (leaf 3457387) (.fork (leaf 3244399) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3473785) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931))) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 1695879))) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (leaf 17046757502) (.fork (leaf 9663807499) (leaf 10201686040)))) (.fork (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1695883))) (.fork (leaf 14227767307) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 98965710602256))) (.fork (leaf 13892714512) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406)))) (.fork (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 13892829214))) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 13892911144))) (.fork (leaf 116559507521576) (.fork (leaf 125355600674856) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 125356003328046)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 125356405981236)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (leaf 14228774996) (.fork (leaf 16643981391) (leaf 16644694136))))) (.fork (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (leaf 17047347326) (.fork (leaf 136353669906516) (leaf 139652204838996)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨(m.sepC 52 (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 47, 31] (by decide)),⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 9 5 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,46182978195468,81367350284301,81369497767950,151738241945615,327691245096976,362875617185809,362876690927634,362878838411283,433251877556244,59379265671191,332092513292312,464033908625433,367281180872730,376077273894939,393671070552093,19596021790,23354118175,27649085472,55572729890,57720213539,62015180836,53959954469,62015377446,62015639591,57718050856,62013018153,195732667797547,230921334984748,512426380529709,442056560644142,512428528144431,512430675628080,477242006474801,512426378563634,28725579827,398961164933269543421546549,63089053750,55033827383,63089512505,63086891066,34536232497912903700540,178141553659965,204529834561598,521223547293759,521227842523200,25503961154,29798928452,208931102888013,477245765029966,472846644777039,543216462696528,486042931925073,490440978436178,244119770468435,525629111111764,543221297156181,512434432610390,525628572143703,525630184984664,525629646016601,31947657306,33021399131,31410196572,31408623709,33021464670,31947067487,31945494624,33020809313,33019236450,26576785507,66311589988,65774129253,65773604966,65772556391,67385397352,66311000169,66310475882,66309427307,67383169132,60941766765,60940718190,56645750895,302267762492004626020765808,274910391472241,266113224183922,266113223659635,266113222611060,274909317206133,274909316681846,274909315633271,257312835670136,257312834621561,257308539654266,547622564827259,556418656276604,538822176313469,538822175264894,538817880297599,279308438048896,266113761120385,266113760596098,266113759547523,279307900653700,279307900129413,547623100190854,560817239724167,543220758712456,543216463745161,279309511921802,274910928015499,274910927491212,274910926442637,279308972953742,270508584964239,270504289996944,379611858025047785011482773,275659881476161254932615318,295012731564574974149791896,295005647204103767823323291,23909610725211147210910,6174249119,10469216416,36780085410,38390698148,40538181798,44833149096,3490025642,7248122028,11543089326,37853958320,38390829234,41612054708,45907022006,129756600832183,116561923903672,116561923379385,129756063436986,129756062912699,402469848453308,398071264547005,398071264022718,402469311058111,402469310533824,394124871286943072905269441,33945864629959086248130,481643276636355,468448598134980,472846644646085,226526510551238,235322603573447,222127925072072,235323140444361,235322064605386,508035851194571,516831944216780,503637265715405,110874169552,257527913381994995692802258,276870726549865660946780372,111947714773,111947911382,110876397784,114094936281,4209126706414113260082641113306,473913975381508598435877083,494455678061052546466844893,295012731600610359648588002,2060145022143449308805405741283,2139382855178826834701491671268,113021456613,1911609144309427916660282003687,116243075310,3050464403865959057973161627887,24989077512599129068293972283920624,2416744296976998214624686018802,2416735832577565334771339530486,85080409585223917500413821525277937911,3268312835528038054057002471673,102286266619,113023684860,102284235005,297423793991242605182685439,28042366043830084112641,478750269027835068952154376,484784271504135513069195530,28485177916386449789195,308304126367774272855937292,2525627403204806843238224007437,27747218134252147839247,308303240906006947791933714,67797605706495997883648211980384342295,28485214002356463538457,1881890119114936044387171766554,233350725533615477018628380,27009186215327559356701,461828407236833154376339742,2060125676083438264403349377311,3050424501049752422387882791200,102286004514,111950074147,4129922732009881355041239863588,102284038437,3773381483992414502928971338022,3525797111177821447951515521319,102820712745,3723878399419406515654096589098,2357267556681259363553881133355,1881880445346907620353327534380,308304126367774272855413037,2079960525695456527984223686958,34536232493505190302002,297430878405763610013012275,3050428136091370625695795515700,3773381483992360453135567819061,2357267557714277038278685790520,2436495720376259463441191571769,308303240906033336071000378,37634654943360616010044,2495908376090808459675139051839,3763492480381408740881655828800,3050406367162458202950262493506,36602664210315653419333,101212262726,29856974740725743986936139547644231,696982703330798953933988280747377105998156,769333741176631113514982233579937022423402410096890213,4120019211105230444888229417319,24989077542822864908519858592584040,372358007887384040822149488,2436495720376259463445487063409,59818018515166774244110451217749119349,30992789678531565876414272769593718,1938453072505124126963317885601132298506616,479948568225676996370370938,301058541254246842370396541,297423793991242607867564417,479958604479581744309408131,400169500385016218778800516,70457359891139638563532955323616924039,696982703006230821012279327862065770959252,3773381483992360453135567294869,25475914766627096899847914417197463,1938453072505124126963317885607733932200344,30830530399284500837764636974944666,308312981777792938081489307,461828407164757958756635041,2047288274341638320295848380206545040609708,1257893376615039338133994246577,295005647204108173386584502,114097164727,2047375332365407694500056957029573159162296,1911609144309409902262846525882,276871759909884336914338236,1911609144309427916661356007869,1125508631524046424078703608719171794071482302765633983,276870283918123871910334912,30551285367443585012161,3723878398533908688737902825923,116242878916,295006385145928715806052810,1911606725867618993227567108555,30830530399284500837764638585557455,6302295199636335897957052345366310529079395700852684755445,30551285345448515604984,233350430349688099058618873,408133343997169158318604967091223253423806838606017255564288135679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 116630136762571358660176247274430030515259256640478327447196668618916079005828778903415431000332121235449877570917293718517530051701596860807612729218599237989079869982217503457080338871603120378679066983650179308181148153022575959050624639704981227716090124237909585209339695024955670889461057968913917018374746122140381712314099066208462723869285656986088565205184037037179719101957288379017228773337755116960377286166777852988642112114060010275351385626798928538541495584258239618553142037012027979789719757837011979746267527729373297810841919517697640178852954454393044439470194068714221272805888648987601400635463699500297359734329826767870787729298607650695451265872545843658813192060183900154991651788829794271221439738428097897029022988591801891316347900586920878356843712530994543932612528305866297647394602337756940929880008516928981313590505203791434470773236399955843023262402727193252715694929879938230779560753154012425175493310875937058042572081749097645379689139813468010348560266133945581746737910101856309044234382451926419869574522980390073683764374975084185641749611416235132702771284543351308674170391502474303885689126841188451386203193682946622604019903424763808874717967133268431406668304685405004010099287156976028400697958161390632262636057277156685439864293837251780769282561236448438623900480830612360127606554082792006645108426818122238659175338613816242980744295162874368242169051568685149894276388482715997225510336753980554914179494537923007896345745510581251787157081177819820668987528362188696358106539197587010805385462971316097609456529587065151557729617920353137096491535527758137529325304296217905930241533446863148963424019997373466687908633233308354000494386622948153501938875322457364720238983566710698325076639987843444943714098285272140079037042713197641181892649176041351448386726955433567512217311895547920279847919986152331794802395442385870533410936913032323003515992998419452025250768264505724996458360822080721856266760274554611922566832423900612050591559757437547220900272869645144024491383966896353941474467493330040201346073867847000353253245160008543106872208293044137628488750646356687909503395331474972874509656062626846882262946883126084772490992170088351064693504196212955592557773564572432596446476472221979669549842699949528570609541187599203061883581610487639674728035959922938532432364350344206594592918246238988910824917409182773884126053786656137813061524195380558795028594955203727107734810471486327256443828204247921398956997909270185393706268809632530977477153655256087117543555093156047586032370080582350664165604839396647760886878766074839620424555417221726196426941861452809698668417919324543849435333890890123647981368548503906035811496095551012822876104514730326842224468174051214607603043205202591963661329113556127692765958896342513412963593729041755115208267662538495602161007563435050955212752870561875472665957999605016973739189745000975960316336566155425872713448785176410733242118431518316079356780455975562469654873783106289937106575376631207342694417379415686450868189766958280886394954971938515096744189696150182492753707815003437140200792246428983356509396178663997056241525442397618593896346959159386652425536374644112662675063518686106402584979658031789680361158000434984235617978635542379630673781294098542492739961106570583770275927053328541028845225899444123972464536906336117398559190280308970071845261312599194639518597790092412437224810037066186715477977407921918805717393225841038496567432739141301772473228601538850504610917145513400956283350463868349837470217584364189569601977046774633145141407954136795410183665720318333687049120052636201808101419790689424023942742905481082188701452297534483508640358701363021715456736371253268454406793233051749508811156396577021172096352602020219661901342065403837379638747149660536777106403696930614421615877511589395036005771604606012042809052124012583438845989003543289865473790271343369452596281451735627435945299820851166962120194098405480516769560804727456551092305641050210136227842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480676610742045980365355,2436495720376259463445486866992,2292419178002394448254877134422637060821562,111947452987,305885979580639835958940220,113020539453,24339961177119318538449306784010815,2268127411667032521142139195968,1822468994867658184605565194818,34831632655246777520716,3050424501049698372594478256719,111949288016,3723878399124258614864468775509,32470161148251430589015,2228553225847625515833628430937,454574999821002989960434268,37192743583977506771551,696981374102783361978372380764608531010145,29938104371886057809117016161915496,2436495720376259463439580762732,23909826915584906826350,29856974733472189105270564448539247,33649779844097590301297,85080409535713575534448343484636205682,36601258895891119215220,23909718829193849737846,34684040540910610682489,288967363785980987213877883,3773371812585659403318149386881,32321614270791040504451,3783299521305050712447506158217,3763492480381300700669818606218,30506011840789780536692822929871499,37191554706249824998029,3763492480676610709047746138766,37486702611429177889424,470287197922664710911758994,3763492480381246595901639004819,459410703171527897864082069,295012731564574974148907671,680637185043761743939122031412482794525336,304684728561435151883965081,276872497779647279658537628,51629113452142761515822965920026098685361439644776384924226206,51629113452142761515795722062456553859286881217740095794451103,6302310171990796241920233635529129788726625558020477948576,32470161148238543098529,32174472690159508329122,33945143970446965805732,34535655962384952005285,29517817271173190390438,31583672463447323906727,36750039967126250623656,31436639013189729227433,340930363327552033328272042,442485446296811935570006699,336094070185633119124132524,324003335781555780356018861,285340291935918021595533998,233350725623694065024930479,372364058473490014717514416,257528946796054668970463921,308303240906033340366492338,279289906697023172663087795,3763492480381408787059264885428,493256788495342665231176374,493257378863210619048628919,4209143638755366494641562391225,113023029946,109799248573,109798920894,109799183039,6302322144612387684416599288040473351018331646328288056000,6302322144612387684416599288040480604868397239282689118913,6302322144612387684416599288040473344819252829254697980610,6302322144612387684416599288040473349247444215252171100868,6302322144612387684416599288040490276274954156316086768325,51628623008664679910740781367627785474927252995936570009981639,51628966314606790301474345213775979434849183320144315008946888,51628623008664679910740781367627557687915395387877448192103113,30255578934535570723530,34682797512225863111371,769323143862398430240060599234428135252019705871078094,769323143862398430238762515100558078406854703324598993,769323143862398430240060589315191785313987327406904020,51628524928943487245831349381727944264156525050477400240165589,51628402233514130968793716764237763149771644641695158620132057,24795342688717003559647,6302310171990796241920233635529141881379022613874782507744,308303093296032159240262373,2436534410725430145565474788071,2416739461273719756116578145004,20447046011897116604632826269274863,308312981777792936201655024,3763492480381300689674971222769,167502525477800362327216208234809529076,27156778182317086839549,2436525944407211570107343934207,2436488466673677744489534296834,85080896313483610685307660606423372547,279811905220486822755186768686405522188,203121971115918910366683922,3763492480381300674281539539733,279289906678997778231399191,6302295194520767940530565816638183440159556717719365882653,275659880251032605258060575,95841588000,2228553227175809090344280789795,3109858921414632362678089487140,380168002392596665094567311982422365111180523290694454,51628598500711205543414037390719147560043367453716747222520632,2436553755900015493231129432889,51628524928949699519896043558876262462495567272916672878744379,2228552016921805903403476980541,85080896432399607344587011642351162175,2228535091960079097015898346307,295010370201160965587342149,422944291231055126262152062291257400769645392415654326928881750855,769331183548727672809374672948671013780054108162757450,2436495720228595419067758449483,277154422952952319775224271699652514637,2357267556533577324573147829070,696981374102832883206426034821534257517392,168822178809387606603971444087015478098,10142403264407387126731452154549075,28383162633512784452456934450775701403512613476674378541886160960618763092,85080734113695610434880810926968804185,85080734133492979066594167933251490655,85080734113695610434880810926969328482,259947093583189105867264868,461828554846816746537980774,30992789678531565876414268742538087,29856974740725743986936139279143784,3050424501049752422387882267497,3109856503120091105275994411882,769323143862398430239005913935038248389974448804205419,2228552018249989541686609056621,2270449032992933821782380903406934020232054,2287990063768852693607158780792,4209143638755366494642367697785,229723062631075845329589114,51628402233514130968826383871462173242264128604021802507965307,2436487257009826217531498337149,3892234614885201898028365321087,85080734143402544010713867017989526404,3763492480676610735434146157445,3050356800613450082206221505414,3050424501049698372593137062792,3050424501049698372587767829387,18243686561005654557808087485114705637470835600,85080734083981415483268999769270227858,3423140386208715668,10304672454430092956116870290117525,6302310171990930008275147182491212281888459448057760846749,261155133526676654541411231,222466703393909317098967969,233349840089919731243094946,298631686324746573507531683,51629113452142761515795722062456553850824400480437691571508132,2227012519653604516969650643044061765899173,299847253152285948957168551,2357317124706043034587751715752,295009779797257610433041322,24989127097901136677734560738087851,85080896432393560500852723380489982892,1911604307868189592411492848568,276872497851704879334331321,51628402233514130968728379226556694228088437611293599427990459,44214974365898902536844484252674918008472383722430,2416735833167915194939288622015,222468326869545973668156352,3050387024349290319090063020993,3464738239995748837710076090798052075432566133040521438744587810378691,2228552017806835285576793920453,2228552017807249618943145874374,51628990831542288623976533833482684188806164347953425616737224,2436525943521749829172438275017,3464731657976906488812468943592244925450777598560450628279940051899339,36158356792969037353933,295005647204103770776638414,30994037586171907878884575243015120,227304768017763046341252050,3723878398533872664338930373588,24989127097901136785827550743794645,2436545286334863663240038781910,19959713518990767974763075358462935,28383270468362135815917719595281257526817153783505117675277334814049702872,478752777568851908727477210,33832128924828120125821589575046107,1260165177169609706096111527340017896493736958324052957,422941679686993036661583476156715713914834672656685572474088461279,696981374021623979145520266242244528083941,243021246520722781740602343,30506011840789780536712614140744680,1822468997523502718130885727211,2297839182273679124903813583852,2297850062753755709945628726253,25475914801685945668672159140975598,253908023169185270478725872963636597744,1911609144309572031850236908529,299842088370339622551819250,3723878398533818590357076349940,3723878398533872664346716017654,30993245270689906310527308119413751,2060165573882382757501375615992,1911606725867618991031228306426,33797822254624552358908,276871759909884328860095485,20284826335851861729320266833138686,37634654943364911502335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 24613882143482714842542636587386889718087234146461341095669407012748149581631090925761127178954601747088272980616274491083897991049204391938867633587223800935535916759893218664979353222243365755373829445170069793014907823658241936525694629682829063299312174290280237076507027734912032957271617550035990729502119142568341852628299944344592422489734465458027766585548259433081531036669381945381234142966325983042466185647849874976570189894998477200091943628630494013118969062901394905396590303256137427448869753547025690358313567780499457630153654505207503323859724309508783878217382870456421147500081769523941611623193991994928207275891607895110833960232602635311857572627965796478311977181669806870234271057662574335549404927785288136720553931866536964241926784797557308530785347164621426750534744828173932159504784254480943504482436419483168376883433046391518010953133762671180451428176928018712149734136690737887011170747648668367948780254828529360782064189149933630713602651376577057048078738165044151721148951367355658640421610110850375422412934095568881461562975294154498323930634333933310815548757110082186749470630101140105638792220227978623041742213771394491834484117953339329627385134420986910348215218408839626812908800851814858049946227446440387549746368376261960012988530554782752148692166686352344554565308515358645783447412317570271320460736347359611045276464293100798336156049103151614271980425227821993020154780764354480495200569971888473057596964555648174155937869948425880455245911002469766598176220952359809468471918580749884402670613986467565431945178227753704910356513421461556959550460295245296508881186357097516280184857847044734348167661061142017846234279263986680966248689367299940305834314818282641636597530194015769185867549383445000353159195276778619035811355151247806042616819824099813676403304067683433722623669987392745324505728199197881417743799030575643662824156017749099260899638748970954179932644539061670542930267724834406690800423043322468635485602372231048648963979628029804008974324366644814971986898672133550553910097364086279200807892005182964808789012245227457052525320744056416830470793094208903500784204735341288948274450821545275220136391566391100368253981304627797530423968285239895464660875746692791853492971258836977841315380009483128007681160286726088289056002707689076037744043427044967877187286048183154387713749430762926528338561127686937251184904754426055842744624101866600786684969351314679312541733739162077881883743771136324538950066779997239896125828480531647591662424991001464605238984309654296708989167138005182250807206025151918335299876838362394666052928694032551463396463675665829655232783208749940841014447410664635007433204469490025372725321456612860730151466317301525210428367036484822412869133595765584904954785271275604809370843024822362926758888829196548504925184355020910134740885526379517058208468021257095873278211903726397061874977149897416219107676455402205440375981468232300224235817601841526967898182254070787089424513660356851428363140584427777979329852374080652073468249414647605280896717902647578447882112771069062608502984836501131047699994931470566708447752396543041952667861098538705839737158748937624585485737815384719171579924113904340677627679313483508478427074153791826004872630612541277224648438658062528666596279141262441408140617090486120205072384647325987198083455950307308739845659088145237620661185894075655472971279926996574273962595697405457350567020355890810318123391543414652895582228065894759712979011361039072273489213463853558234943614882721242221711864033217909613648295884326265970179445217535939106348746026409913592130030982240953998898845122177761725077338950134270599815554213621883777735990864500634411181018207923012407234893921156717458637316259123778150948774740781966329251792201665033825853561228419966892117472)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [51629113452142761337389760474211568723374357577709316222489602,227305210955804592599897102,35273525725333334070287,15416473566350498960768513977291793,1911606725867474862646596965395,37192960029470452225045,769323143862398430240466237492753280695720119368946711,6302319153284223758602563202927723888813500778058521777177,459410703171512495842432026,51628941800665908967547859166413118272138078287140178384655387,297430878387744801109087260,459410555597586292834472989,272040041290279719398937630,272040041236183747312161823,459410703171527889005483042,259946208121428378947195941,454574999820965605759783975,1238086335987229865071686882345,3050430545678742395942117086250,3723878398533908750318340183084,1238086335986941628096317264944,10304702164991478743359784409109553,33832327020622881016240913838642226,20608176124192823071773857920717875,10385831800987052239343518724265012,10385831800987052239343518724789301,277154422972770233947747054236986676279,59819560017913150879960194246011720762,28383405286197628637631359929353885355148385226803794981987499940724872252,372373504827760416759911486,28485195987986680091717,1881890118967272017599482238142,281713808976379604833342660,696982703574088819461061451322748981089477,307104350925728376260302023,6302295194520767940527241124055968574379318259073327830217,430393531643407235837727947,297424236695074984881853646,296213834703536110908839124,2416740668871193653455987446997,1822466577016127052733388952790,3464723428847181838523634339152928776060387457122929268835292305167577,2228535090779487476296339297509,32322569069099636364518,3819448340680709352,307103760629918017554519274,2003751402991008639111279139738506539570413,2139381647728746745968543929585,3773394791769709966293831423223,84416120086088964778120943507185505529,297422760703314519340651771,1822452069906255648387078722813,2297839181240535336186712069374,10385851605610567035968202602878208,279289021235262444668556546,272041074794409176534127879,20040902579736923990031048924271906,459410260377623521054332207,31073909396492041102154636983473585,422945496385536489115127691129311276854048051085449005303241905587,233349692191672781339006390,2436499347153718307328715691447,2436495720228649482054496196024,28383014289622598101047314142450302593983262607201594227353777089177327033,80554071763676408329481365152939935322790885840794897183020474,81960142552403024820580581983738918119859855212889831371969979,79549735486014539407267638845227174216076550722215642119017916,79750602741546913191710384106769354021529784343903500765369789,15603727121386205571398392263990523438270317097784429070580037792308013224984238560703,25560142365190620428831460554477127399123702863316645414234270419258052978342933763521,370025925411832313613919698769214730262752986565299178099341928878754710623682,646734919429467488697871589880404895703803752614655313337683711427,370025925411832313613919698769214730262780235820372121478244128291270617667013,28383014289622598101047314142628795675833943330432193723003807425861195208,28383014289622598101047318527445956220922914383069833855679168182378239433,358266453916316679410336864340832509373277837206477968175705954479415969617354,295009779797226828402890188,308303093241988962637878733,232513653060588323643779621404215548065828973234027987969331724320634369676750,256318839249705473468569039,2139382853850607218198875575760,2228553225847157128277437027793,51628402233514130968766496168726151092847571330136529574303193,249905248999749882156749770228532811227,229721881895320133060367836,31732093114755835893213,232514205631666733501976156593596954515565837657381164179626748044799523427807,27156904261108635735522,31879288760580645819876,6302310171990930117170157138823179403418179793997301814758,233350430349677102063457769,28383014327470609063864406464096620367476765079456296103999002338261210602,28383014289622598125645087857128632791528552169285557052535938337306056172,28383122182071037066338079966651742544046970926460185014980573618704225777,28383014289622598101047314141647328742918792002201150917554011517063665139,1881890116753464543982989546997,3464741531808504159714453016265663961056167894870603930723507720426998,304682955638128525574444535,422945897899272402217226960918897036653634870686471351762169370109,2228560480287986919146734949887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 516458619065280623413679001183336025505088937149385005866513149493800237012262100271077821677810455490877603328648642037705012327011131540847351445065898511673909282720020577242613152817869160924735041233005597210113080015652080486530609970132700679365444646043447012520783714103585854677884361479347175807903425152422844316263883025564501731194601475529429062657230747969808098797913532944575368841851884187139014988537930104173685772833700803163020088263813025337694644332056877976292076055133208638241474592364100068097065654811434848128562920073972906037106414645739490657781384910704203966489757710268196648915944534017842059529649070470356926152170288286622714748890140990820886412620218675094548668763280203775744134805177781559769892048434732608785574522260694808617578806197541617843764232954745307449722283385517594180299263168342854881967464359224077097025465582917709889446883999357520431426225575836526062886887496554040889744081405832188361037651657924628899168496433458564587994017061095679664601807000268343040792791565363446988466605330739491191302737378407182117518954966185821888022028308834901203866768372250643358717018058276459243092324824084814595135081306061322464063518430735747533555501178033511021191834299390488271667977738876165806567999143236247981636347140390705055456734901635276238646425753107854004673758990257663081781726356705367188926161412389632233751733470036998086973143617203812725028005224923189518436815427325524745852772325774885601468061308121721896749364950415165660620153271634643406641704013205975541629321218918054887540796802288105697471778776232198103609574406745905506164625386279917522031992325235095555809196129798174578574099225734841552921901530495492870507458641212650494363953860782315269958332654277316546987453364479282624088789112075165764417684614996160660505009316934434654337532350124527915547640855184880877636278627446112372384402020332122338717675532666902910766098426346457203059193308656658016277681635270386146354265887028735728162582423492375376094189638997278641124384473488240993121081702164402760150852107169003830996951570566936761075563675389817855140369684562371719204236988583252614894128066037068774336186273372985562854658627893659120707687422416773482238965313321264420352447741613516932245563397250759539861625558876773705182367430225103978321328381888374046117229220082890295581910035112963412626334475270656970030434468301401953903212976333302267162786942728227218049839722890328653035870867498453676540301999009809725176534224452255265695815267648378186633325433581236482259165389794447202426073512637753373911587284893203910981298625343847392872570181862122387811857262267553809328604370238750826927314858940653057463336109615158376446080192311007543625659521852595256115490751763867678621987020774834129502016197334973231732635704726804954387722882550571780741060277145975434375777982952247772405923054586526480116693103351126842998055257427770524075763048535864017560735450859553161058452587666089366102864435470440867432208770625020349301555773207353796074330814742835320588228909446808065276082022313454633084772052937915421641487304932660917032192384975114759048340173926354276620763691402390986705768923617016656403595044179223206972686724373202236925869697969696430034890093394008829857418)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696981374021653717518250292483452143015474,299840169602647393511413300,3050424501049752415786249098816,1862084288445315304944275396170,3783299521305122723869572929100,18700092839518514647147110695932992527376501094196944535739754225131250419032735815265,35126762546024131368546,31731696813386354169443,28485033816619727230564,28485069849815329576549,1257898213499882300444222690919,1257898212318317783456016438890,6302295194520767940523253926846453990825741126016093656683,51629137927157275661282588002795048419633014991235336551798380,10385851615280202633383372511417967,45169180348124061720449181978663891161248484000578630847175826213072737904,7302192384999163925776390898783857,28383081742146818054440448802929315736763407917160786642642422147474265715,6302295197444083441960697724691711349310447090145042896501,1257898212762012445133373871735,1904751845872339547289842830218759154177183907431336894404996263315644964191540861,307095643288031797257180799,232514095203725184852955557637503158115827699668350176171765802209846993622656,253896665257491712495839708123055691393,28383014289622598101047314141915079252071449355047413340701693169545451141,4468072241212069511,37488251812315718522506,1862080658273259230326254081675,1267801731894731082500184086157,276871759891869938404857486,3723878398533872721526152500880,276868955662447781113239188,232513653060594906265272896495255186385001156208629338677018414863031716812444,28383324388255268465232220249558281721406362031149436634609363353439835810,3464730012472349167606793234571621097479051439347576987525871834502823,10385851615281973592885236000528042,51629113452142761649600193253640292708501190853630264830334635,2297896001934756937470709077682,295005647204103772118816435,1911601889721474546360600401589,2367221859996695764190116353719,276875449258699078823483075,259947093583189105867462342,276870726603950640061486791,251482546468226288100480713,222469359995307095705196234,2297839181240535336194228262603,3464730012472349167606793234593403157376165413361691201782995769104081,93912721064590861102217224009905175045089913116370,3464754695844962729356578874060468082457832192698170513486677602997981,3464761278867528303818160832440343130360407616592690569860008503416543,3464741531808504096849786651302216748975731552666214059720937582106349,1047157852548793274089747350239152580087069242161138634928857350721785864770945610667569452785,3464771154707013733672185709663401518944593895142272627033804075439863,2109692848188682590625582421756,203120790380165410545997570,2139382855178826843498389608197,28383418741480157339352180848494591851642267337015865831574643339590637339,51628402254468776203288346584517891201688897440450806856029980,6302385000873690876621409668309942434036872868576078599967,51628402233514131013444212474595978059732493469743904850188070,232514205631678252636577257334305203669382898859158367079908112702156557260583,1677063049808832362910771954400180547753778,696981373615975810048128034555024592476000,6302295194520767940516607137790774158409199976022430455652,257528946796050267701942119,24340010752750362510993420037789545,232516193388587159267084262583089811253643713673855758580210577826299835062127,1257898212318335824243342088050,307103759765284067192117110,298632424662947659642935173,6302295194520767940526576510058051937926474089349315303331,51628402233514131013444216463091281610502215694760711474649007,1904778085208196364948557503621096389140879857235964141046731079607324016840546229,38633489346170740973505341661688135242516556892650132650413139705231007745409087272388828761863988711574918666239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 463979558397417473347379584152051352542774131825548345175517697459506633864432994639855642840110679745669278915191485218832534354505894849456670529274071719048606178827725006473536637683135569140300677979968840788377671643746375895315261562025216442781622101872743767621050341509899541297915771064436745811142141601195339220070342188269054970449702009251805504062352698679677561876990035845997948749570558940135914580670576381061590878473825476991471999675620436820334122934266810933190902855610237439253752528414862604190607814934767537130213077378453458955992914973398753708966714040592268856215416366832166335974741404107876008182494379220078538799213460896712417869660965717623742874073588370273853110756038527182363999603941968362898333550305856093070185824731238460420418089525566398261054241871121450233908210784154073344744295206963203916515509633567348158337653132615310162083933575725926603773113598813480157558948014391666960751840908879850583827599018237424229994526949572701518265837204619176992733535724536737558219488585284321499040175149952575345255419816406076968902319905789830710329707193971516147810569253072123013919536756326390268598879382775902641688675813597690618566652129330171807929729019866406168320672212064234623495697421001062619735908155610645973718172938556422416687687862802754999165659462359870502949161934135778184008887298799495412067685657536276187358985216093017453233622316163310019629214374743833233514000726835683683770263846601258975367660390580049358524914634640834880316905788316360407284550392892691084116473941391722708374142695508214444937149425196167758072627698813588532547436576727107794891093720725520344665743978740241077663354636526172433459198443541195218654165933785364112728786844089982113150926335787138048418221078048402778317725503798418932966929273562208306298134947788131853586732211624194447669585569809427684530203161641422499015788670162394370726379213550327018588657178950766843463625924587798141142467735481411584384634821891980392552304564547755780283579428443320184066577751292395094885371011723236749941158406023493740675243779454505534556986812018619488131545352523645376572607132304640004727699543192035149913276889758259320116786847795324651818040921672386314072329384734128697317586691431314710129609051541947852040313363003985516248912415693867262099816984386214443229257777377202711628104773465452351022079884485141940830334870563019140859407899911744722197972443575655998919569398344420987453646775605912862941206702327660169852270960618047751657848168553205029220021489074015084804047308905831738015849123622878915691570642452976492640873859090451151818483855529769446701958059896500026327593187643131197500505031233417466371891886615307169562412262110566819562349994920147135126679116752222760504270986618785903619151917595140238998809631041447959183068803173523432230202369165101153051068139720531444167001914005193963411425258812767229800777055677901928080435263023764333881191785144292759941595219906858734075462765644388297307946860715295091737420516215793726777096315226864258018561107674507358548325029981241416976115465896071597717955745060908946164456433414946831056303803192280457057641926606663090221387689055581496554270820083244940343439185984461111961234936452348056573173610734889861830)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [272040779574323240392759350,3783299521305122776650426030136,2287990063768834666013166671929,10304662541236600526158422642956346,6302295194520767945977076718090329352994076535955511318606,28383135662045174380408302915388737087892107793295520232742911518260336739,93911516584765433378765093347349070734819622918251,422939871096947761262135053936739417537248676176621116974630705270,1881881656486462648809960183929,307093872112330767941441659,1822452069906255648382513879164,2060145021258005580073203570815,199392961962955412395102782254962546817,25475964284228668315058909844969602,2139403409131369572242070608003,280497946928776286155479174,297423793991242609478178952,85080734143412216007620714575462930572,1548300533174750761236008152321949088369926944923147608562805252157417215918392618022139533462,308304569089632041884653719,1822468994867730253194719402140,279289906697023172663285918,279290349526967332749219999,2287946543324916370087401494693,3723878399419406447471489751206,259947536305046874896701607,276872497851709278186150056,28383405286196825168609230434216114374102214605888452623358439747535247530,2268149173217463502580470618290,279290349400862145136531636,1911609144309554017451727427766,31436729082983253711033,379621450331966111025305789,6302295197078708032627972725406573494176277058941091059910,233349840053877738473429200,6302364048786218100797174300284180608533562645667820869874,51628966287656698681730455856423311135771514613530931762567480,422939871096947760895689078134150034987701554475522750273367054654,51628402233514130968826388523922526691724170228441361700624825,83086567542028948170751430060726688189,769323143862398430238681028897923650238570757661891059,37930559479656782993908,577746220416272205128439212546091389598122136664513018,70525840083323638876486211396564103212763709676030,17038803907059098692996503823927397755351570943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2318752801770994008974669136601481862292804820226491407906095073087382236707892346090252659308844112743010413359091182206741754403740320873469160531999007886742227243391935678106156999547680191294248608798479714890799454774698070249142867926522518729041044781555629730410030525587264367225290841281814556338681059600542816128796606371288056995961047559392338726828682777459597518001456886192689070468072041483313285702233955540587723029868838008334475390536019043788409328030619871353664504210774816309090304947675673492735578067167007428916610474596506353838297856793612257709165864165445688572596987842862623346323241781842448350816114397781200268660020343278475087338610889449802240507046539437960408935293067425522233595637599443022938767423187838508044639597754390635837935017815123522723970289337665325348857917877933905516165928864352079420334946748641028771102406404423428262381885313770384763533424570470992202382810623833411943619833208867798917769772583912978574660377721804913134196886754050575223670865768284328254287180699936003405172058903983657664601081452677544709189897825721382140753156686986046885929287638554201879306808155953697160000302301493046192804668311369490539737870510700205903561663361771223449638776037884996839235611026685370496565034969734211271312492971857458785240453524426704296233379019492588056977000190270901571171208765766266831324169492703239069528811608019170281002366240644512174762701428390966398789865799091981904125123889171199599354750861693156263727999235663839057692048453522536207824734496035447286836280166486391967067656129795136839097200270199761963688218421205322695292793534262418613291649514850953205876628906725066807363382443097394720239435595683002264110279897278619145442369798297704268093894118181785513798901638909103555891379775016520784446141720930043782279058472894258628603512315132617309079670370128218273374658609944727863347029061578610484258782662768870538148140817922689605468499388163443877528922285636432204616338376175597966774094409189099169920293937836786388141213227364710860151992345747279784809695535682753330963724598514393849305668178434009870346954656971357026486834519353471122595859533116163396019776302021998819038149459220632630000139144167181377015062111858366844939251029078757217332399074167089569600922301253061557537023794639183972508551442881457798363113905470277608873945693880202195267788562385164327992477621395582398041524163696887879560596687040465241134419595912534070925026871031792716652624162396937512944166539539865760751557085627945385945992285343061628226151760523895355780384897821352958874002068727928627699242214814914018150868849602218729721899204831270247987176375482411384788431160695638856365121989615470596306260486661339503668814527391915915019658018489344648777798503635578225819655689094668427832357185710260242717074175002300895806963576358669145920080336294952162724279833296438456793891360136486977213596970649146049271281634430981407332660683678165024134996339454045613011544892802473742581133749194024043022468482895728465822260)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109852876785516261938224765484,275661653156333624854223411,34535655960183508998708,167502525477800362327216208232658147894,9735180998723988426722458997408368410831272502917907749434,1904751845872339547289842805662905693148232067600638314279789769568849270627965499,5513815960464363002984519284504869526519590332101883648336892848282174,3464723424026196057256752214556558684438329101831195180365479921457732,163510703383652418382148109888631773765,249912064354854254770968840865172986447,6302382007718337622932234160699254126053087699857944353365,422939871096947760895599635577951410263695177374662858351881362006,10004900213916384865793528074186874817009522589388600777303,9735180998723988426722458997408420400692624503884286794328,380875801521399921608439990199761500941570145835230431169958213084746281982554,422939871096947760895599635580611164507775654056971005684817861213,43733697987831625904582136760355530929355042319384528103606147479898069599,28383014289622598101047319624107467445391176751699974713389943630104140384,23071475821357231754601123218565420633106335176872426398856075391709810041704579635810,297424236713100378507418212,30586943388243852857990029369285224,245252951054120384636087392799660186218,46493628115405263868217772973226123849315403441265641536318807663641926251,51628402233514130968712045672782021915367541789979016716098199,24340129601038763005572956227246745,310731423478581585657076378,2139382857244862179753859848859,24339961177118580614623372737944220,51628524928948602813810553942254631251009181324367080461179553,34093060229597429734057,51628402233514130968831837030207435658186525071951100286081709,6302295194520767940527241935372174272907875968088687254190,85080734054259980406329507454762228399,41525058277018644040683630883381703403419183240899208219319410832767228592,153552027870888401300789945,6302295194520767940518600979715135352499311693622722960152,15254214270175963456093280316824347,85080734083981415483323042964798675782,22828642209829015620736190480212477776620904075754382316910222366228678550235752176498,42076510453459303044259528489279947848829541109699799227511511993149266825,422940876217905047518028836446874636187492753992791414916701756300,769323143862398430239087033656632733459388631254047630,1822460533715320677872888355727,3783299521305122719464814517137,6302295194520767940530565005361636557866796209957068086163,6302295194520767940527241935372174268184536692306367224730,769323143862398430240628546317412524599774563737541532,34535655960184314305437,280504588423245939216587679,769324972166845244375028519962051975784497039224871842,6302307178834506280702822132115052053531503164015515016100,6302295194520767940531229619418950142559859595054362663845,93912497991788045997238119256429188690703298075559,2297839182273552999923379870632,6302382007718337622932232213280874678828614374974783495081,28383014289622598101047314141914937690618477170659692388035276134349413292,51629113473089731903967439012810366804517187812997816050785246,422939871660986939880270957544962801932184236140716024836029422559,272037975254912675455835105,3050435381382128947448821455842,298638475933664552598543333,51628402233514861853465866696356843561932881367694840897477606,6302295202194276011832531710610627058554517300809737444327,422943688359461546836482795541383454640204338106233568206133664746,6302295201828588364844437198799303811204541152856963816427,28883300214535773545715048137530348,6302295194520767940531228808043331784478766982658391809009,51628500409012275540736835249323768901546516339617530421451764,9367714309161590663776013419285736226524251146836870962166,154209028377282812233795473597656734718,2436553755900015493228981951487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1015049964789225463853014978358154494211843057866818569524236869501302705670053468267725483657820808779756748819504454533890563248025465422363869935833501752098032594115963594661883910352181791538900694423943239198193670949809066690290542012391828995224059824206211991492969915594743321495385685443400452346771036769965182771182585333929564620840185002289519906031327110072107070800188398668319504503627012844775326557236506302452987751423746693328902967909022503632173247654443316443163606553282488110983933504822278654441118012489829041109112003804417272061398222221152821569850230064414738908698198751461909867487905701828228211687242227444915871617426919244447262574890635101976478575201489726677673658086477968483243120963029240103004120584108971058304667070523989690541268087464881640943536636172133752310071501794014121030345895287338597184658485322155467207243191659298925385376792453508332048407913122170724734018381422405371506999605975032357668598137267175009514134759235754741252484293227069573399032970039217078971553125400848958545614753304149310293821962660134382033311229921290027774144175301376780215522725192008563709234111094574713053893670334035432592983080142543565966112981071781858678295479290225865399388942799250404216169691027991418655709547522257296029928496377291616541370596587075482314620376043897380415841250631215355188176040936840513759044263253930682538235339541134600017247316087064812459883628117456615862574563088175010773762264983144177765644682841562077689993060032822721747003362169030751697887971648577419175558778331570913703463321106147296841473137807923669262471097130794074810958374774187041410239606909084720047083520449736966388511227087911625606416117332247884922794999013660769512590888052310106857303602833191556326369565140530662637365755178679561643167865648754716370613977222054841733776433721750104672524404410354907861382336004074428013658901794402608289826677806073361707781373356506269998507910565509115314071153402655193998979709313333910354372282281182979007823024185838264908760224297568946028764635269716625131665478247889867633193786045798307909638863534446603580220153459724038151532222140654797941674773028978884455378407615864173001858540641237339399687009492115308417865362573860315902689825115594759584130494175521667041780119471005211042401583236862236434757248306234151772170736310265771193991287553256083990100225059910458661968359780624140811995923861742013777438187980536870654567452694262592000256454857635299068607057247591960148138783682105713004715289133191140735586634513478526198116329647944947910343400911869471649630665902831450163137915333915381488286681639208719462266362576837397418204625783391787228419563011360952732611401696238230787566318301825242732202890499131973404079973270312600084299213321674416697980814106957635053731975612631513717129431956738284876255294650057172595368394024083940918255484903868792509158426749293090717183962690151741618938866626906938595724038622381987905569274118069512384511912666709213905449149364565437207765875899107538578646907038941864474058616403293967072756531091584326157257580902134012328804927645604851464463800815025696906996091614341265950074705899579592468240893066475626358914651385774232921992810597081741042544281974232433307962513)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769323143862398430238843644748639663454081528254700615,85080896392775852466333774888106892363,2971186667128732985179490131022,6302352076164805096931499095194568965358251063471873727567,272037975092747905303878739,5675491713306306624538302364895767071774202280398870399845568936680536,769323143862398430238843644718418289823955182184307847,769324606791321567468687366763998737895377672185584777,51629113407228621807066308093494171536989999566251108112538777,6302295194520767940516607137543186151733688323677575454120,769323143862398430238843644719627215643569811359014316,6302367044866002029294010477720054222265999062761320226222,769330087422461558354549481122159078873545644445015473,422939871464767643888171887310173578136087904809254278458770726326,232516856104516157830585421034305096996793361031801700263352037028626955509179,297423793991242603572075964,2446464529916591988832194567613,422939871611908170456710183649497846182408134521563371279341591998,35273525723131891064255,769331183727269760637235928526399493974171352013479360,6302295201828588353953405911375485068290383925316014054850,769333375801145552886115439413032690510339870293237188,93911516584765433378963163756439609459924893179334,422939871611908170456710183649497846182422641631398746829438066120,769323143862398430239087033665097722953885059976011209,422940876217955931158855732311584349035899849674339774808817147339,2545511821136540349701912436172,2228553225847373309856448683469,3464757986050412127350020638603425887166358690288358752817917954629072,422944090093972612314802499697357025358189327899084967922409676242,6228756360646544170424594925253485975407372702866285239768,28383405305943482458293159977913720371523300235430072932100245912772943322,769323144754466351800953058222346437985641602621906395,340167645539915685520968785783045963245014837781136243912317971018305676516834,3833465556403377220108088989340467446943898290266401386526613987264323196638726972650943938774318793776823399419663883775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4271456800511085796812087581325317344948201652157417809179057712468269376150870089276907483094508231373093043468117082066219573337573667714614254289658873336798650640019614907937435186226109728295020187947946884250188557980304758126783264715580008592639410095499410934971741359850716862780009239137689139182960891866639384169048853244907939693607808956717969015664169529233863091761487022027640728354612714733690613484799518148210006406923532170545556607228837959072914395631733318883454716097227413231484254234585992080853822089733393995081783825427025585656630548593674062950928814539203884621185630019273725591122037105768838887995737307902211516766600866785787524380148622318765298399294710165958793664242299731259054218779106158911729329722462134095689561136712908663199757755305114983705744816363981436386446513646019454735898277732222304955618827148526382735705694450077658700940469439614434988886155280165756084555676638293611146376605104751782637688932927827873464465598111439898127723645052123333621006112522209702018343298812559604017803701120160247198011992008982338731788699725413603120374740363130853459368659651665983319227145228597561004400418551565750833469518907533155825497980973637967552151986685025857640746070717769595013226305910094473769387294786943237974674576463592923173106085572277240888490520462081176663208197927024584551685054265051606684292422506619064039514666688825700442482554547932721752199290712398199717125691707601063333117094009269469985805900125888675479187890803391001100848238696802235521520292285269909656332202650150899485406341165917270088331161545097334778624489820777216533863568801804207437519678698659339937889487679549582719531870546562925847887826567476005642281447529244317102846987942082807890870353526584065621291647488715888779274677113912328367104088583393379250917140764809123142433464920574156667643277527062715787100563413632438598685161626951467925196470145354688150106413874360110478803360484566892827887770279174892550277099654547689864084447708326967859850939868400869117860447368989911799320952730968639797149782114871698840676973849801517262396665223974627001023430216571987783522982693491135628873147207903846737744207915469076220717840759850452531397796180689523573292613244001107848023467952200289882151697254677842244397973345809917109747246975738189178164620476418134242719783014098990843990309554588904281182798163173173109945148539034446633441817794630823656787777885007770110885064068026053652609500503715530097125730482775366458898927846575640358380559095407743053484048726732490708269588971169156894701931426504633873487260462609704873799913273880559457248632296158351548726441721296241201340566094262214574345434768074809878339311991963598268805212195927088175025000069569715902725589354642039722304476947125955530883105393876677475843424330581540316812906378017187258040444419722412411653788854723971388725276324093012010504405186437423285325587750269758777161121202971741745348840859504172023982537076707018892349068963554158938)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3464730012472349167606793234571621097397921792470341994575088930004646,310727143257405572244053673,6302295194520767940520595227465960451893707406586236116659,422943688457637052654919551089660983109585922874006186668854615733,422940876217952938003502478622408598105630616199414214021061287616,28383405261506823813078127499401916508852314010930414217261806626889015090,51628917247799391151709289513837497798980553446282967020478260,310727586555814253532684089,3109858921414632362676747083578,769333010425736220160385660696343678867516571832491835,422944090093993565498579920371059318304708152073831289398137986876,93912810202216172560039642651094118935294274445204,422940675350628560498831449546084855291083716255924770753431740311,24989077542822864854470062235623320,6302295202924714581951583667985240032939357540452368916380,275660765694750343681974173,1350395305665283495510594019418558080524193,3464731657976906500786187598013827834856413625907749590034102931955636,149554458494732306290311559776452517815,769323143862398430239654941098935807321838598850093015,232516193590786759270714058048840766518642001730220270026150511296591265275879,310727586555814252727934953,51628402233514130968712045670753780955002374747584291587497965,310731128330676405767249902,310727143257467144896126959,422939871096947761262135015821125908218189721337815293786296950780,310727143257453950756397053,769323143862398430238681028897923059834678407289118719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 32047149121349756015369729226115359319772393172821199926796419792812301748738548937132084998868245610751772854710706178728908572871750340286634382461761747049769606455174590992096949680171090358682049970372390316436085127346384321539377337705936725543291786228507010970047082559157767711813131747305082466459476667298226775851430093416650401340947008389692506034297981925587231690938446055281251009200612688542957827919479206725143223684861397264814677354079148493842199406533172904303668926451521293664379332519017169495385400373579031750689600592153566616734965269438599705951435628928209419911508080284612667202728629576141213136407508894643773715395834566650522504094835100165627850456396613186472573550451357777669798194448708672892014263048782807551858592795027866518183008820977657384876469015564687331584080225165303625811765478590587541670307576627927556925549040105159498896017897630373758643932908502805860672582117627325988462937925116965151874499789313905605852731198416535042039035827283623669863473629597014250463396725943510752888330393133299036995062817897750035797738824827754484753002678986828674171256486519120760777075677087523101696953438917704875203673615218254100195948319826573796073097717190000584906551753073013312691229325488772216808682735259952104583527564524471546789906286444401628736816353165174365263791319617522964782664500459552143037369898084918227115390931190952930630192903771913429910431457651529161789321906988107307845854708749755717459952812259266984464303135730461816358942118990955336039399139382665295710688011707565734631463772601817341049794452038809755704203381157108795318239277304771364304561158684874134053903219837810656904055529296605575278207097052252590941016288780164107998614159597915679229238644818934653979838200818613398584652531203494884063111922080622399683986594276461828830850154466420555602139972374173716250865768849933569628887019013330441146050093913135020135712114961421519336441390217860083449558995917202740793747474826554287112883116949129302204356229122907417322800195215838825520935245763526029234381958923794135380789376552983445184634981269230536251351918367884257419914211627657767418885808070932677539607432731971702836232891046462147248684869881648756538202724603331313885280764133274344777733555772553038434840639367079123390726980319771397442753507501577734205345420158088603733982313916994473845573153335221170233868322513073653497878470822283817014431194287000033728756358421491512246590202919802780419969689321334090557171919361959362895028859045401391530493811030049158793705901294712740799990385901365899959615108822700339264794111600523143001847785186680308541730646539895762973299214793673649437152455275950617258388253131516931583730211131928508155685066113100195275139525766374965865024177564670496935308357143342542760335337899838120746943512717374325412481603064810019109841741105202739660335577596826612520748610367581678778426809402508)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93911695164956246028882594883974949798599137173590,11463808176851249191741363382570812569644441694,93911516584765433378745250038945988273538080186476,769323143862398430240547367125123258279342762500563177,11463808176851249191741362497127097031585964313,6302358062475511615198887798957660094381355826079350399287,11463808176851249191741361463136638190199513581,51628402233514861853465866696356922794932131928159078875144686,3464728366967791846400385615001006077972393368055279295385241738551797,1125520324473950608834112512634177927665966823960420857,5068878104357469004499375179257695582470804518961649470277551834538495]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1188094847782166230676879648511633775275809806871481522203758972977095421185977735415798251353590423268569497384108974905971836113100182860887588160222135520661729716265406110712749425443627938425347079608117910111347744548919813349516181223106996772726691759986163803344394690760856288194983406834380014168686917854645785379508324111434842747711649316689250897241729588085697169266083081044873717509264391000882042862769766090645572512712426723217398345270591650945470148624660850331807856234595630871105339498044460445269669371857072585752872205866220669891713183339014619973613849168324282178199814644665277408376148998140559447179115555451981580482125604045816983659667324226467441301614960516830322854575314199682877514905906033175656955710632658674145028469404397305149118640690834318107779390598478928468536962965577863043431525531231013352827839582583342425247857815555811422450168177371232669846841592409762802934457347508871714421374761211015571646985724916752758101329549038870018594461673043708183594668880715140882849252191505013280399230490650932284716007258691832340519788910952985183856335727794471812557318494401424065733151342601466318912508164080602264902419203516208298536757097394367394915356254790571971826408269822519002670661059849640385649271816927874550597106026842303679482029594728201461940292364102728156535713893142528483704981743398965132813980980590552947090788685734062526529869737909120920621266958703844821472302521367178399303798034583505515823378487187164480875662460697063804668364856103875658261188793610675384897686332593171987047349051933747085644547755911669570168060524386635227621056063472476311217689715496222661453199371751429965279722115122857973755353465263985406260075390949778197520572160479091020954435715219466073524992234132599876992844928429684364847185944660698983849506845306496027283834164720477106021039619510923920121625693810706701269606456676011427922125382749773571349869973769300778863093377060101824345440746352833217537474173243623632353482417751263902077766185813289376777688476909000735955080433605110137619004886256990667918626238576902318016388053880254345309810748484501509791800956783223061422386792634274471172192258538281178374092995655338551513019625236312648778127548714071569262003187055880781623303701490741557702318370881557470245520155054475425096456920889509224343873390503833583441047166714738011074582702914680227656087860210570584493356634329048872158499018490404098646076029854947783782274475420862254133456903757809833062355971781802618438365640309725220289688815894565881028621849808136388011797161489287236866912363691416928262916640910224364281720333386978473190723988050174967964455298076186651888419117213094460605013589899819362524877510765051740056211639731828549251504911278394904535675941010122658510285890656435405175299603079418898559933569684942509793593096349590804321246227481097802943037374029154561311658969102733476914676545303239656902724231368327586454316081537901513)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1399390646588287254851240412980544506438178]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 35 s9 8704 (Replay.Compact.unpack 35 8704 1074505988539449401275255836710848392817672329564809451074626098066949533330412302857441413009214540107933206631556412551263187147439510484700046239726779506650816978890509666377041893)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194107792756608239110718983760294749691166942019244605308928 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8738
  rw [show get s10 8738 = 231584178528552284194107792756608239110718983760294749691166942019244605308928 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194107792756608239110718983760294749691166942019244605308928 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=157 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194107792756608239110718983760294749691166942019244605308928 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194107792756608239110718983760294749691166942019244605308928 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194107792756608239110718983760294749691166942019244605308928 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=157 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
