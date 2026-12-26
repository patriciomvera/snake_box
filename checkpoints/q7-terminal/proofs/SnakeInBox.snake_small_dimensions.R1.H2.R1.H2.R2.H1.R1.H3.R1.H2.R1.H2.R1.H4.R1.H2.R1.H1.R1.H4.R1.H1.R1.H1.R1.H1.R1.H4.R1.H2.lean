import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7526974222789667537028))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 18143082831885) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46731190509587))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 83418980840614172431630340) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074))) (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))) (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 88521357582479) (leaf 122608365609119)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417364983939)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 127005875298467))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 59926672416811) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915728511147) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130304007577765) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349391)))) (.fork (.fork (leaf 61026184060971) (.fork (leaf 61026184060943) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 97318524526761) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1499191) (leaf 101717107859607))) (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 103916399583387))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064438813))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 139100906021037)))) (.fork (.fork (leaf 9298023808194401697948) (.fork (leaf 9298023808193998979228) (leaf 1564735))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222010417) (.fork (leaf 35737953509409) (leaf 70922862534705))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (leaf 6912925767))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181393995)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750395977) (leaf 53331750395921))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 8265082710607389065360))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 121510599237829))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)))) (.fork (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690018337) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132901) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 131407277777095) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (leaf 67627280851019) (.fork (leaf 59930564976683) (leaf 67627415068747))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 141303419363565)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419347121))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 9298276040562678857908) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))))) (.fork (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358887647) (leaf 141304358756543))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304224751857))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3195149)) (.fork (leaf 3244303) (leaf 3457297)))) (.fork (.fork (leaf 3277077) (.fork (leaf 3277079) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3375389))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3309863))) (.fork (.fork (leaf 3326251) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3326265))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3195205))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3211601))))) (.fork (.fork (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3178857) (leaf 3309929))) (.fork (.fork (leaf 3457387) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (leaf 3285391) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 10201653272)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12483387450) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 86871082516496) (.fork (leaf 98965710602256) (leaf 123154966773776))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (.fork (leaf 139648178307096) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 123155906297886) (leaf 139648580960286))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 123156845821996) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 123156980039726)) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 139650460008506))) (.fork (.fork (leaf 123159530176596) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 60, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 27 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,81366276542475,151735020720140,46182978195469,81367350284302,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,332092513292318,393665164447776,464033908625441,340889143185442,464034445496355,464035519238180,367281180872741,376077273894950,393669459939367,376077810765864,499224186818601,23356280874,27651706923,57720213549,53959954478,62015639599,62013018160,178140481753138,230919187501107,230921334984756,230917037920309,459649822396470,442056560644151,477244156055608,459649820430393,512426378563642,24430153787,28725579836,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,178141555494982,204530908565575,239715280654408,178141553659977,204529834561610,169343313154123,239718501879884,204529832726605,459650896138318,486040249208911,459650894303312,521223547293777,450852653797458,486039173369939,521223545458772,21745864790,25503961176,29798928474,21206896732,32174977212080062009437,208931102888030,208930563919967,477245766996064,490440443531361,543217001664610,477245765029987,490439906529380,472846644777061,490439904563302,543216462696551,208932176760936,204533591281769,208931637792874,490441517404267,486042933760108,486042931925101,490440980271214,490440978436207,481642737930352,34536448719079703908465,244119770468466,525629111111795,525628574109812,543222907768949,525628572143734,244120844341367,270509123407992,239722258862201,270509660278906,521231599505531,525629647851644,525629646016637,516831405510782,552017925083263,31947657344,33021399169,31409672322,31408623747,33021464708,31946543238,31945494663,33020809352,33020285065,33019236490,26576785547,22281818252,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,66309427349,67384742038,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,274909317206175,274909316681888,257312835670177,547622564827298,547622564303011,556418657849508,556418657325221,538822176313510,279308438048935,266113761120424,266113760596137,279307900653738,279307900129451,547623101239468,547623100190893,560817240772782,560817239724207,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,270508584964281,270504289996986,556420268658875,556420268134588,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,379611858025047785011482820,25962752060549764298613802255945926,3723878398533908715133967536328,27451673835331179581645,311907879299243541086212303,23909610725211147210960,4026765522,6174249171,10469216468,36780085462,38390698200,40538181850,44833149148,3490025694,4026896608,7248122082,11543089380,37853958374,38390829288,41612054762,45907022060,129756063437037,129756062912750,411266478346479,402469311058160,402469310533873,411265404080370,411265403556083,391706724319651455163306228,31289353326164871090421,33650536567599693697270,394124871286943072905269495,33945864629959086248184,191337842970873,200133935993082,186939257491707,472847183614204,481643276636413,468448598135038,481643813507327,472846644646144,481642737668353,226526510551298,235322603573507,222127925072132,508035851194629,516831944216838,503637265715463,516831405248776,25962752060549764190503219527389450,25962752060549764262585005237047564,110874169614,86178107663,2476177510334501902959153615120,379619974628471217820340498,2079965361398734984301899256084,111947911446,110876397847,114094936344,3783414369405650210799482769689,461828554846805744978694427,473913975381508598435877148,2297839181240535331792960917790,23041778044314926414897535674814752,3723878398829110705291095970081,2139382855178826834701491671330,116241895715,116243075364,3733781910583041524623104545062,301056917940763964056211752,2060145021258005580073207730473,291385511383846930658562347,461828554846805749273661741,295010370147117758516138287,278084965896596592349352241,291386101679666085457367347,85080896402689045516132031130746425658,2416750342639168027681126224188,113023684926,2436495720376259463441191375168,297423793991242605182685505,308311653576219430940381507,28042366043830084112709,229723062631056051436032326,301057360662582140735721802,102284431691,110337495372,696979375635865440794415236090395668844878,478750269027835068952154447,484784271504135513069195601,102285480275,3819501137640591701,301050571450086497807700314,308304126367774272855937371,162185370026511246986551563982979010908,113022505309,3783299521305122794240196153694,470287788290532664729211234,470277161668759962972721508,67797605706495997883648211980384342376,301055294375075096216506731,1881890119114936044387171766637,696981374102704108421036125896660724355439,27009186215327559356784,105505788273,3723877189608053071708579172723,461828407236833154376339830,3763492480381354750471275680121,10304702164991478401066422056653180,111948763517,301056475002715806500065664,10304702166201142054406405964435844,25475914766627096899847914416869765,37192671763905632932231,111950074248,284130628156466261864092041,3525797111177821447951515521418,37634727005355653271947,114095001996,284125610047548079492993422,3723878399419406515654096589199,2357267556681259363553881133456,101211345297,3179184781543543384335481311636,46773449806549502104435078530350984275945695023510,2515715418195150098764623778201,2079960525695456527984223687066,302259054529800367040696733,297430878405763610013012382,2357267557714277038278685790625,3169281252668854067275066937762,2436495720376259463441191571875,2466273982050450724810612576676,36749283289814641971623,302259202175839138057359785,308303240906033336071000490,696981374102783336584288512231770889916844,302266581756288516842918317,37488324078818037895602,37193104116044647141815,3733781915305984538622387294648,691534197451538212190534726467527252087227,25475914766626949163754738743677373,308312391481982579375968702,301058836456195225305223615,301058836456188620449812928,3773395991840173693417729036737,70456386216624323759461067773664432581,23041728506159402222755218484400582,111946928583,115170382280,2436495720376259463445487063497,297423351269384840449135051,461828554846790351815905741,3367340786149004507199608328654,30992789678531565930422283925426639,3783298311641415349487571767760,30830520495764186554687255288386002,479948568225676996370371028,301058541254246842370396631,297423793991242607867564505,101210690010,479958604479581744309408220,70457359891139638563532955323616924127,110873776608,5709671416650001142816093063617878126127649249,3733781910583005487027845075426,2832560357779561272978568679910,25475914766627096899847914417197543,308312981777792938081489384,302259497341767518455140841,37635771961429442105837,696981374102783355927101626065835537732078,195868859424670205243167215,3723877189608053071699988222448,30830530399284500837703066202313201,3723878398533908688737902825971,116242878964,25475914766626949163759140548284917,3733780710070000138483015848438,28558900523671824005096054492926455,3763492480676610742045980365304,102283252217,3773352469772257303688145932794,23041728506161468258095874416710140,30506011840789780536692826153062909,85080734083956028483959120700346536447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57530741283229029592000702109657235603511506421868994154965575522546091687099318451757151291889925492286611969713676236752475199958109227043768496157017292602781946707394576365091369774754066664074241515931643931779049430677070718101434669308277330259155020670069903022659369945814504664707662176725351923967382859183610068674740096438197094846488678021905593942137025474738477584952162882693959412773531098279768550137215002436070113736592848317486628771969282858142569001692618348388556873898015402544820959231107687677884813890344641801204965416395354012422931715655621668700806554069426886930799443274029585994137461173806405411712129757175238663352604116578238838428489990693630200657183213718742779160757905523527142657530580255930312427750401513092108048164793470672546097771037650591425234706270296592759546671369534658912475445860889953748602014734699062976975552746675820346717354427866014024339848939080652359056768576386098181840434751043288226176768465561768727015010351327169828891608837375908671327734697180983823083946087497267114828540820680635966353375178503847092848210418426017044968709730739903831829880205858765486235371719588309407620597520468039690996594104980968331933403391585215628233915801657587840970884557853956168769249429438256426602877299553881509900058146367113313418761648364229357269866023742761562222803552732938449358653875603526430169858099970591231073751014385311138418613333223562235810238301963355565990259784024229725259802600138177915692871021635701278149014008801438193497252480592415100013059826338717242066409705942108260464981728253300610991988389021888576438020293766265513509325551557530822795032293698468728467085944576361250165495366942429538501967508968776195375905181690797342865001687585694200859151706934428375748905628468010923165030549295138961113482728855613107110665740579567133435374656924335630316196983238458958861262627538043985201976038140093598759278726322132793327200037937540826781006753445175867714632636610199818347631413408442297710676964475372199191723435667503351976423156719528264055185694045051119125780836335072980715285305833150579922795128952761097846919301763325365504181439669648754422654190983235283680827400249266158229043646936647113608326353136250256032268329527753211091402299900710003601548846585507242026688207315034052456486971246064504433651438421877437598061403254867256408660219056252828448721392515311339047715807234588909948896711842662848464047426271776564460580034172883646823006867215242949351276855877800139268685974312598791757648555059457564306505980389867421211924615896797633457413788021486610061873320588439866851519604811853582973188152221538112325991969877714503562976589126904302870821502492135675508209989200861761002786105955542306523296732752310064353741084690534410721875928507142862734755597213264753230797994332555507569756228306432000095905942506496124435282341197763061977779688029301309512990093724606358184206269119796834892596293049105433961728094018443633044823516469116211876857580136703898944358747400495793892219448624689962166846930302800479797232694316537931887509954102280017024515878313617656700440184521187929994938889646144188711290993954750715858204154864761238986329540886432345924239026992579902690509889695514480485230667755511526346893138835943409869572186140260688295402398714619511763071363423248511171597819721145975932746470472198786457383088368637271359490319885747589222193858983118106095707135337050720855246863860357803854041621359280328404173491292291893685876964796357136087938268212820754135189580347395665675591740831426014660892652889173842320893069438055109866077772342426078834990888188569427743921933291554223140880000609502585630940659892734484469063004508321690057414123136198945995988374137629255943046050479101604785305848920767061957438171886656537326851811520258438780026512779752311838666485060548969544573167692443288106202585193260935117271588142198326029894974697099947871707563415283135487288210352308766667691047982790175877107480768125824708404378762233047273191615870271642802927534100629559677815569675177337968229368760827122992653756405865931690669506252863143358632865398878649812739892539156521242420978571059052055145450915866512598871224701332573766839396568068169000324063457599558327980351818566593605990435669333424716830793344079059288903011095909836063843284623072740220736849803141115373683714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3367345621852282965716307153408,301050571432061101766021633,102821302786,696982703330828645146361929322973008728582,696979375635865440794415236090395400507912,25962752089563983969367094224261645,3109780340941191465814249509390,25962752021863695313034906650448399,3763492480381300654490599133712,3763492480381300654491941310993,25962752096817538850997489246409235,111947452948,35130401201400319222127377108668954,114094019099,113020539420,110873252381,305885979634683029876970016,28558900526089675536221329599468065,241814238730091270764696098,461828554846790343225610787,3793203032468739777816115024420,30506011840789780320504639868670501,2466199027616526871086307971628,116241764909,36749283289818937463344,163514598081719703039442596497687450165,34831632655246777520695,111949287993,285340734711801393967174221,696981374102783355927101626065837685215823,83086648750900355681845256572353122897,301057360662648111433388629,489630011036498777707057753,3723878399124258614864468775516,70456386216624325530816945786311742048,32470161148251430589026,454574999821002989960434277,379620269776376397172642406,3783299521304906568672933286505,85080896283817780883480220993607144042,116241961580,2436495720376259463439580762733,20284846164662158320711406885868146,23909718829193849737844,166172485690399667443894345174160052855,696981373615926245292694270235690526577272,383168100815253521239532163320635263188547134939370105,288967363785980987213877883,23909772878986988360318,32321614270791040504448,696981373615698460698393135481845781009026,256314707179050564649095811,83086648750900355681845256565642007173,3724005336778040008708384887430,2436488466673677744489534001799,34240472037204135481993,3793203037191682791817545257612,3773395996563116707419159270029,32026394321216353145488,470287197922664710911758994,459410703171527897864082068,295012731564574974148907670,25962752021863695313052498836492951,33060384698677232177817,2466254643221779512487256396442,2515764992124405357769662272156,2515783127635229228480132158109,278084522940494462989243038,2218658173032152656622277759647,2387030109256473998780303807136,2466258271770738336373847757473,2515764992124405432542358540962,2218641246004390513975471248035,2278072040624450910164612682404,2387030107042252196196579414695,2466254643222374047011697201833,3763492480381408751883483222699,32173968282603196322477,32174472685761461818030,34535655966782998516399,34535439789602838221488,31583672463447323906737,30107896891158669955762,36750039967126250623667,406215605132538870822867636,340930363831959589640278709,442483380261475680100225718,336094070185619924984599223,355439244482730615270085304,423142632894712303955415737,423138205676134613663027898,253902021312832249476518587,324003336069786156507730620,297422908529495076428681917,151133585431458815287268030,279289906697023172663087807,19554540751508868847466178162594507,1257898213499503969488221246157,3763491271455481050856539722446,3783298311641415378067088446159,3109856503562975099229216084689,35049271596843900279592537636475602,84415795567524424396280674722102874835,454574852247050402700890837,493256788495342665231176406,4209143638755366494641562391256,115168219865,113023029978,116242485979,105503953628,475123491568991181428036318,484794307758040261008233184,484794898125908214825685730,489619974782594029768020708,489630601404366731524510438,109799379687,109800362728,282920816586820938068792041,282920816586820935921308394,282920816586820932163212011,282920816586820940216275692,282920816586820934310695661,282920816586820934847566574,282920816586820942363759343,34536232493508411921136,30255578934535570723569,34682797512225863111410,4863953572553265909,26566446318966466548472,26566446288180140970747,20284796639806441709950702827737855,1198451700629332496592531133187,4169536812676645655879899419396,3842686782198348028180892357381,291385954105665107338072838,249922448552422044946299815446302200583,454590496815459948310565641,2476148492572930182314990342924,3819512132756706062,25962752096817538851023880478266127,2525695107773648276458404778768,2416739461273719756116578145041,4576066273292423955,2317670402009005334650303419156,20447046011897116604632826269274902,308312981777792936201655063,34240327906621554660121,30831778316589461103425851427263260,162185370066125326029389804427701523232,2387034944959824514894530220834,249913038346299138246847887147439756069,302267467019820483630142250,302267467019816075650634540,2416735833167915194939288752941,27156778182317086839602,478748793378407555699512115,156867889997223168094216690581917799225,2476164203885642158507327034170,25962752089563983969364895201006395,308312391481982578569745212,2436525944407211570107343934269,291386249379750242970800958,1125555035717727387621891896995810424908734679542141761,264782796933714012697236291,34978161647371867460420,2416739461273719729718365950789,167503012097160015910174668602534073158,2436488466673677744489534296903,696981374102476294813105850433238800831306,411048357058066173695497037,504135645168392620147872590,308312391481967185406956367,5709671416650001142840272022768066078205317969,2337483489923144791385045078868,30845766654107052020565,10304702164988673919436088834691928,3763492480381300674281539539803,2218658173474874514391306998620,27599572119661793907554,27009276309303088255845,3921925832277013384419533460328,32173968282603196486505,34535493832798366831466,36306615475246240863084,10304672454428764718536550725423981,3723985993964926174641591161710,3109858921414632362678089487216,2307797108824709400086336639858,4107742508908417907,2436553755900015493231129432948,2297837972314715717163786212213,2218658173031540118692564702070,696982703249649489134464017534816590238584,696982703249649489134168797521465664574330,5397357526731373475494443725714463767805498235,295012731672674566862410620,32911838036754411623293,265995560126495510560412542,144902403769621935339899124595428037503,15173025213057470253266557074019202,27452052210267646137220,36455018197933184127878,1285060426603059688527158629629281181504392,298634195532362128828273546,27451889966313866498956,2436495720228595419067758449549,1339506269842891821955671142605384213730196,20041100651352135686653646905906069,18661936406338383357950305863603094,2357267556533577324573147829143,1372184672503439754331684607323863545418654,20447154954256206821151155791467425,286547741313379242513240995,1372184672503469469728330842999769879417766,628608254103506612568437919512816461300472569293975172124856488875,25962752060549764262578405214032813,3109856503562993133419739550638,28042438110221288936368,3549179592655147954,1361287663909043520254777381361671472124852,1361289658887129437629985902476271889814456,2218658172441244308334932792249,2218648500297250022292939477946,2416720116099134423836301366203,259947093583189105867264957,2297859734160186512993977930686,1328615239529489181627798853354296383771583,461828554846816746537980865,696981373615817302942164531988236096934851,10348711021246370549860057661217721133750162374,301058541308287839143498696,301050571432054504695731147,36602375944750834127821,26566230119793120908238,20852842772501821809555395412169679,305895277640419090263315408,2436487257009826217531498337234,4143813095423579091,23041728512206245164304391738004436,2218658173032098613426749314005,3423140386208715735,304685908990807507532911576,3763488853161210035830299431898,10323273131373531958878941419881065943535282471914682127329,31288920883831541240803,20365421138231644363140675460994021,74445774203715787254945616538280203238,493260478438632557954405352,33059411797997385454570,162184639830034395465161396604795720685,34241282748907394601967,696982703330798934589699265315005591983088,67798741600669224645452894423341994994,3763492480676610709049088316403,3763492480381408725489834431476,3723877189608053051911195857910,34535439789602838320119,85080895838114635599865756829499790329,33059303711606328693755,2386991415807583766335438623741,301058836456188616423281662,691534197289001589638953642132495634568191]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14734385433582700822392645650616356164628769608132098703408277144089875690406440013681684812247356030563181671604137599256600008047235039151344292601727003508193979694394179959255378475119462542850629523444473029570425765634665143116265199953106171520615129076727304298031088364212279384488272074649208752709409990656202651182868954064078012336345442986872284206470082230080716360260847482513936639686363855035590215295775769961856763797045065663178583802300832446882626135220772885887178407473604576940025953715179701060018250188986230233073497680465591643594134374669278238398559250216972860097400689560401280097275689606348683658434373276064154039472523641070573123792556891271874451080198468115672117334229669918155120195104656689888768493586206051746886801202120151105239173925856748635739138342262145288942252016825972573898432037737561787315041955601644860046029310657989784756740438243715183850430828618344775444492976034091798016905984665103944500090009057040782837690002761262390048629673892216258426215632469641406166612120830422601323216774918630542898979664752017207208248739770875413222939408757465279339998295729251763169491518843165393573399377255717901237086920217211141092675792894788967584910714547618615422065047341052944454431927267560067703987771227751347617968748555046857783161631777156254576106318457120170747977573572968618538291066586244273997888757557586504506164122736486733826411663248099601198257629900174592688484322771555786906571790765849065664956694432763874816478582510911689538953551940666017325461223917374218727013969080458331073427996799480512176134681299788665202232984474411825087260512819938786807561514472562691294909365636963856600438440791266525014673321984902162268149703583523547710978032362175393751828224976182754438576069146789078123539609686318848741086879470325015076218466928425914220065691610834157381604513477380899627507539097459847205594642814278291423149169000896878919459021042160947132030815507522290050020499651313688806458799092186002045070760993211184412552205423452559887788992002611210729547077037054042115639088012447027885484821256622922701327283394094446310957601046543189315692327988093583321382664916704051318386897588622675329594231272802208362348519347576622938369408866559653949548511128285211751742904309253593276072220033544449490642167894527468835597070811202002490880980217459863271314218829121351700234229774349369720105379454137628794071573042989748725809320105580046680290366262782170628313570858363264459875721517182471089888745573411302805724105435703605386131033719482857881648784367028543108576719110527592345458021122889142964891986386813918758457883695256518348905155566678338360340777434164313218008041858245436989396875089934397093793365883391491196162807437191203005307183418539782313403274355357784576080206583053036431912783953517870430472632576332322035902800155921340701239954348739578085844375862862665340648923958216083352355523604808577296805453281596156560386943032199316331401028042007595155376631652809891643796964984917045110130227106177011576379220234662658126186619665170454754487096318027678076339495919693043914821275430384408732990667569922876766939525023196192097616034779675810447962799026291301645319831925601590552596385907943233407797303625497550467839429668554218867292322657531675763335622335796845304846151236589129285886033706853463422858673150177530645219481937055870361411323007613887917480807600475137549094975144681096726263335092573739276428182035676877100287846354762615441039078842212445844278662270764696114914846779569008416042632521560520432708245652964487483443200201623268836967699354508516615031732943923608985770764872032726913494479088404661991270064198651441688167536998283191179222647718807488463764981392891163987895262779321560461453491017844141136443528622045174304345040970628941810687251016678755084086744507546494548867127767394657331013494399444186705008110998826765714017762815988204068157096839125474086778)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84415795567505076860223833260879025152,3109856504005751019983640269827,36749337333015270102020,696981374102783336583550101968689448752133,25962752060549764298615998326019080,3423138174298002441,1782829525430318214067821089803,2387032521352242679496432882701,297423351251352848142472207,1355848464654430051046900471439995635897362,262368634679266714182947863,36306507388855183971353,301058097577522590191424538,23041778062448813709110373809427483,28558890586300848794977315641627676,297423794045288006176936989,238184952586128548187149343,388084079850313365321618468,25680714304861597832231,2466258269556516533790123365417,301057360662648111432373291,35049241881443712377145271124759600,2079970197102013431823213237298,217632180869227479251424307,85080490189924980418096507144166085684,74445774203715786664649797383481398328,3723878398533872664338930373691,3179184781248305345582339822660,2069166696128345225447508863867476994954309,2387025270896251868919224734793,33060384707474399073356,223678285904993688700589136,37340732067863076672593,3763492480380742148762907874386,20447125209837665789903279863272534,243021246520722781740602456,34481304688683962324103680413307993,253908023169185270478725872963636597851,20284826335851861729320266833138785,5709682301696517132684382637595283649372755047,37192960029470452225129,2436495720228595432264582239340,304682366351142062699189358,34535439789602838385775,37488324131594596029555,307093723817705459116807284,3297028587833332853,4594082886394811510,26566536406353787360377,29518339688731844580474,37635645810052944598139,2525689065948707438127767753853,2387032527107626839289903060096,1782829524102062568768185963649,37634745028553745962114,19960278086147424687357187027768451,459410703171512495842432132,302264220284781502705276037,297430878387744801109087366,291385954105702490733384841,459410555597559907776631946,259946208121428378947196046,279289021235282238562309263,264782796915679820830971024,2486073775323033812326495163537,2812711000024906160495431029906,132938216022352212992438592439810921621,2990941722028486155076035450007,1267792054142494204109090362522,10304553583165017636569135665091740,8600633083084024112648552952435869,1263270388335738592512214069972866346652830,19797929666752245540180834546455711,84415876746671973370733302711711667361,85080734143368688331677951454622815394,85080734083947566003203784101304636580,85080734083962073113039159651401110693,70456386216586847059251190246918001830,11107110617132178985172921622281200169293321383,307103759765233473282512041,1842276036823921285408309908655,168827047389984028249157643444226364595,20609146767118862710722271262971066,3179183572322485750752964515003,691534197289090749127813928426111381804221,37045548195469024040127,305886274782577213576647873,2436534410725430145565474985155,2416735833167915199338140570820,15173025228775276867791585988449479,1881890118967272017599482238152,3179184782133857213492353766601,1355827192138204139176572763836292007597259,2268180609716298314190660703436,304675871025422751274800333,37340497948865331533006,280504588657422124186735823,2070078766931262169461083608274,1822460533715320677875035837651,156867889997223168094216697181403485397,296213834703536110908839127,307102431599752552551945434,1328615239042711351140158763148775758894301,2525695107773648283055474545886,308311653576219420471170272,1399410589795486789484453142734697555498211,37340209683300512240869,1842265156787323341012868404454,299840169314225702336861416,23041778062448813961316353404703979,217632032502421442363266284,14604850333388930756313263725516014,302263925118853128749946095,165508034357877941549547489902951273712,37634727007558166058225,33650104048291151484147,33059411971728812840184,31288920806856328877305,37488252021223999968510,22433835080338885350656,5709682301696517132684382194459028742048716033,270825949751560991858005251,163512407106055497606972960848680129796,308312981777786339131888901,291385954105731089848112392,2832519253416520878227651761418,2971186667866800910915966473485,10526975422710952456220912895759447642076747024,165507790493534478637549062653671511313,297422760703314519340651795,165508845664166816708965244810104018197,85080896283817784868445319669868369175,2297839181240535336186712069400,279289021235262444668556570,280497946928776278099268891,305885831898583260891944220,483584496656866072398337309,1388518230497150359338124037827282993124638,305893801648711407458751777,2525699947904559663630645040418,3763488853161210035821708481827,20690444828251811459265485677925668,28558900518836120726630940724335918,305892768649057676350330160,3486193907448908450652113343794,1377607923699807780424429990072978085909818,217627899927345770741667131,301050571432061099081241916,3723878398533872686337485444415,3109815400085126236027799541056,3109815400085126236027799639361,3119687488328099291270843733314,34683914569881133913411,3783299521305122741461758973253,19148912316906225125729595191334216,295010370147117773816501578,37339579100177643246923,28883300214535330769677722660803916,1377619889185985844709109853239239274796366,3109849250008075445639591138639,2080014525801965701904715870424972638721362,1257893375287558382342231790932,34831578539474889774421,3783299521305104727055732282711,980081014338009270775059137010055346525528,3852687016578092112534046905689,3971529260349488618924362831194,4011143341606620787721134806363,3971529268319490997043607508316,4011143349576623165840379483485,3852687024548094490653291582814,3892301105805226659450063557983,3931915179092356450127590856032,32129119577628637827801841764046177,1260184177003132663202830574301420334246934048705549667,980083673118519399100934949865848626615652,119639607239563780586154025749323388261,980083674092193914413082402358827340207462,75530502050499799250445957295689750719478672516471204815770987,1017738592854284283386404072192874583226636327419319660,84415795567524424396280674721834374509,426764392713056352966677870,84415795379334564111387180996718663023,8028959799020063963227816162058742427321308529,20528215261982803525615111791056242,3723877189607782855722345993587,411048357058066157857314165,3367337155829698736953710187895,1377619889185985844709109853232639789110649,2337458097758224101335254603131,1361276362793781473747503820885794070599039,308303093241988962637878656,2476177510334664025948669973889,27009276309283224032642,2337458099824367543779434042756,10526975425369732966343193404892724109021681032,310731571556908742536205705,217629080951382431057450378,1812561849989813828709757425035,14848506667860637198618251117598094,308312980876996044913448335,8028823679426749931015216438061133184681252240,28558900526089675608296524681811346,291385954159664306829432212,86236982700962406315917021989124600292341467190680,84415795567524424396280674730961245593,84415795567515961177601501204367512986,1377623208523675180339728496511211187869083,76735705583694772752522574078424941086978120704142936411149724,5082246163292336510699923869857041593314570317936408799620720671004071,6228783314758051631446908180111231392984621683800370976176,297423351251339651318584753,411425156850630750284798871351846632238486109283787286218872067511,11330090846528293830519147171959944665705878968,6130703582602608007694534855480171953323393677652081120704,2258249281598848435769336534465,32765309057824266589635,170826325633996288307573801667236861381,310731275093833724735395270,318448124144229351576508468457328984227441539260366188165655077249701317318087,1047162329490045356838885883210842170430732148099323142524921888786574446224337412629159908861,30587141450182345155273775549158911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 50830138150551464477051250803300980153411701294304772753509283361682280248014339434640214576132650993914304493516605961526217949954658143214378682306112678116865738552298481850445507912308794787851569177170155581611457757547350193883126525731948215286670233862188138000540752273560251153775280589886402088004325695846523422118189769916051509868457871924626770214801781208710435387882845477611067091363132061397684259407886189162576451810329388250343391452117612833802426885112690274639924758395083109747122581038369027068209775418343848400939567436839194612531685441819429298383681543605710795923266049761735866641118965123977859682765514767339201725737441130120153100443223613762242412807868681031714894224300225168088960090206234271330856354878626381631335227823598670124577131346685925892484199537102462276239385892140776790541533444275896410100439735778138840372586176544737247727133451562109930746006675100539303225443633847132720664997084602753392025417101488782448635127179715008598563421283387623440728818962561779703905269364759838950735737550053107153692509881947556957540986582289910731414848337102299826028825131613806161492506981398116802181902662392390508845319670389188625509107022642624759224493788504148892732309269975370597304715143316761354864540538175018284267734315771637010982837677225004947106022078905806992089663408866572717253185656402570565531795721238261076622151419997871637220665828098299400824135787493321983788373860024771158761853484015452678412301762315298781205701759159045249552426540772664585320330516398980410662372360150982312789084599657284736251227440723514507503507983660650719244604292023205377993196211201796931811643911718300467336719484898961127157581210587844041311118064683054740347706872864302164228127812312420898693697385564913002004594868859219307665573835858394310371633683725285713456329714290692500208566068532097459814601950661304580423428792993689844209556753650005124188438608022371358820042359391949002271895332326598911290446055757194590434244531005414541306137632708251465374864858379022998381365306586739843880823850500852756025601499726010703769504489035199138766357988776899533018457266624583945342002895674494478718224626917044744766684549564547707510416265461134890220093300021621371522490176048124254110277255107362684902091493255428091275912533187792055232261978109044925575404210386435473602560834759923570551736996361641933192703686512082898172471234044036464004262754524374128596143289431349490167278592738143905377978316042854756220431446319095086273962651114256032703239593610061752923608783945237840365444779646302371028158102622686176233503047988695817883117138029048719702608296741091136857362621759697016225780012954841414511521895325648262907269374848915696229734718347000967849378271063547860155467890417596075220440642136800380003737325542822019624667175476374702990815622766349880474677097572351135537295947120611114111925653950815467957769255988358743084363930766701828361420499021817392620866407379463626733523491230596327218052206271420997500773100505082128475538948175930734786161120328122691075551169655780086733562204684703244717797338757064110503762683751545544727220157116708266456089196220223382062947126518117677589474761300739961615457835433136153351348169201908891197494668177084094013737117514466375698902337806600249386506228598003157476086781033306044449497846181639020546484126697852805190929045439852032524704546387619681816426777785569512425810578330897796961508124528153830485556542310064262214983059531438753624119676022990075221479059603987946580934080050667531137274883308111202558180331991718457865938768103186153828046989864111061312494744011874372580468302879456765142497779938304889650366798643755145150692497389921109388947759011881886462825352080705425902422628696666629103018354337316617310701096)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [341063766586907203138795735794416780774754437576053982739884381016014211716677,3464769506792024823156579684757192783459907501097680082697466973951896,11285489356129528426022487224204966256275232666,11285418562108652950893188939459384593281062825,28383391799640267351298700777530923282104211632772294362930891082297153514,8578353801193158647246781000490292212526146157530025684791473532594519414849678449984863489398782,2139381646252881112685143660543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 83286502087637444363559841231770807329884265077528565845097684489953674071205496258091755445092017416814747159714233947938657345911046404544802821771048992138235651718723359158378181854459174747182856766171962339912300427997411506890419648366089402262586266850670138692065855450549425158456801055208242887770236713016213098332261537135306742184989778261676794862937135452387639497751301060417833121375770060417830150850702606050235671525662085712973830252146926071306515002017680432790397387672720574164078422844445650563177828871803655645266178005677260907174920382569609666453741482205310771663936213446544869461207648623122738477563750923343826167772766725028140455660832294831334441707926978198950646565564272603080823792156096202816343130961268385342823989538201499164203308824412327832253744303366974904185223245142808393549786016205702980290572361105190331937233548312920734600614365403079424914539317142946341164208257078196238940043172477555572257376404009569948762360328667221529843492259457440016170601694252673768089889237231682043481302438469099324314514262391496741816311318068000075331927727559515819564085548085194446684907325291339386663234265676224373770142510549042633367939865769325210563045719276283201497675820317431971358348499799040612262245580118549047653668650247549507744419494581970487278043391874192431298991907414010476475090957699764812654358394145173191004726143217521610130676283877100995599075928886304340483997356159293783261314979402735875192320142892858385462161311535032380474713336670664082239057125417360371397428376984279450519494729260430322024821956530765646681651461552649282246881899975728498939208471069805485508116433251427132517139542392654168644500154896777910996123089621842516053820485369624691646681491142527539563222119418717023795373728462562090715639942761441943098904945730527321739302945087083023155595174864254877495706234432760213750977379598007514015909794538581031622237692875770865326271406391907688923934616296861699883900459073692018637874936535741690450824904096467454714399148839556625927026537660784484739992770062837210228988010821517544363786174618371030364064589417836080018909339520144927812973297968339698895775717874799164784625638529314013545618091139366023039036716743711801678822324832215630915122486225141457511556541300153072288071854679582828981143830455158969304651699967692911091921130853827922281481173573683304659799799201327631456482433675661381512382980443678351585925690101908146072397661483955535908644014733820643515854354620637762211042695628066721222537119783436692621545731698562063233290144696790109959773089285008827448736256933245727896619934099869927569293257962559382898883326264819725053256921372306513101729386064021037894121744399747021)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3179183572322215534766731335761,383170293290880326385095103404366472040116806667376725,706453362241682542143012167110380143162758162628089942,8028959806996405533222039638571026842432772188,1822460534305670535827316447325,404831085163720419809997167615505401374596319713901896705126602856,2386991416988733892787251746922,11374539855196051052929875496587751260333676672,26043881727983313431868122499684502,217632180869227491599456462,229719372687713364970674559,162184315222353895374032518914072779136,1312271049091194377438654096397823047768451,3549170796561996164,2129479336930903436314551294342,307607415238876057732008686323612348432749843947398505945898935222229067307413,27156904261108635736478,90988468654164063278576585186748124561657142614434,1017738592854262504650307114428086551234803611275041207,20690444833085301362622327384840632,2921756107035486145809905490361,6302379018583496550772456746686554977754269650377709099451,19148892559434359068941996992371132,296219591114641966700992958,3763492480381300654490329717183,301057360662522765765614016,165508034338052762015884501670828841410,579274657343784501690655370805927760746330578144090486994442525125,11107110601842649133231145708547086995431233993,37635645818847963879882,33059303885337755949525,90989450175514240184911214103363960632233623689693,3931915180125698449996263856607,1355848460272944243715415792426437421177314,1881890118967272017603240434147,270825949157147413696125419,1399410589551454065621359553380287526869488,980083673605465606363897633511916497213938,90986952208937075476908459185558033358427266882035,11107023490220844563331071406626027869115652598,156867727846897155285511704429425465850,164839119984004684795064980793152117243,69429669253835065681688460307942805410552233073151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 58513017357202663631568444183272152185371208641407220393432000377870146109514209000964603134812010692135980862459061815788868195108445900165083166435426048581980375716605939098688554121359613621360416917411537537453699609368094673337151295653906566783690299639064599841333289846124159582964855789565638878661123198244636151792696160470532462123821505840005096765101177044437980643667386096460273766226775362391611802580893089573650494570050377292775133922351410014179881170307873428021142430824172274461220208377052079576711342384977301677804032653275465382778432290280836908292244167889849184773748637358234598142195822578120417475460722090948158403284816365251172057045736448508083885214451263865544891551151496482811057267346696556134906319629896877282563162204380372749582015085820971511023717201419969277716610210091990667738793830019686871080290648307409711825779844854566115894729287289713261591645638926689789429272353791494191148768504223465267254384260795266155578067616636667332049325926858979096953944816415061797686251620325581505246107483525981224350120583756020374218723836167581442990004410147060941384263486329451180848473718061194935803472198551373219602223587440051235798658130381675185188314976834934311271909059403594580376959858165878920605849457183143430149416267704531952738194609895181211683669560364196457967527443556142930527667967832430951356509578229366110068654894987792586958431878144580763139015429198758143093297006967545368891726828649059825273928824874838741277703451619186607292604328434875293200678213691415600528825799142279805808898053347128680928644876892877851370274047970981788157825926270477439232174757144456908503775324936634850900365164920990116019160837529137793148274531201934438533830776208734546403295908255832071034336398504477516617962719870692442858721836954585916182560375038271270258478872679202959585925063576583706288654651900717530053803235999653199063359378633757483165095586728211623197914285267780276864117113983465355480460416664660153027126488057260225771513401948419225013002989889419337756829217640453028882434069277265552830234195015701301027703824730336008852049858818648315509986362367242211163156911476625372065477923025210938520069560155741349421135007458455838271644500880076802313089873152493815525937246190012513032156132240210609646610426008109561625865474820479018600317827005211523208956751651881528021083476699963416525026423301980905745855163552164364395957311311206509451572840535131317982835048637485513633813159108646470754377459980341460053530980228395683662544463126761603550265439948539830078675928044017610101063979073096828069209804016457097394339338887743420709367279179328748385688040048447427891583607471408781172770238905630709126420218552920732658581549516237981524003828381613952345576688900674151485938242457950465710526858946182587434365370947932795962506930747265335891608601289627447820029320940504299568997191464268740215793940488942442323915742309363654408733054338557925799989148653003930752223675072)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [89893100656949148411835947707836692510929411775002,30992789678531565876379096182626959,745380460314478501564329812605359145288421286392502965,270825949499359412725258994,252571494337902819915676777259990653684,304675871025422751274801909,33650104057087244507894,760343313274623674438515747765334108562040943325879037,1263281686773702764297133824401469494401794,160191122354913103394498005236146903856,3783299521305122723869572930354,119639607239567407363612869636847508275,696981373615767788967370575634326090685263,4413961343039824602679835324538999616962338868323808385947,302259054529800367040469916,1219691643868966260464509510757169528347552,72450228210301701258760147431847205795,2436495720818981314615835302820,538814737303128566913334122455995024167486479441796016,162183666145628870042725544627421125554,6302328130556559029368386606147395158228959388949514460121,224886768011721136313113562,2109697680940103650995024862171,12668358687956731286584220757447906304490609629,6302379014198144210462203828396122122311059953672684215262,6302379020410373597436085394441161018649623424947624778719,6302379016025868685443376639830106520500774365979827149792,6302379018218121141439731017135633769575198895463725964257,35126762546024131369954,51628377791409708730078872187004308608066026837422846470167523,31731696813386354170852,36750166096499361029093,287751354254497071139167206,461828407164722774384024551,259946060457416992473521128,20203617472906831300767150811782121,1257880076069948437562737531882,154207811066232817224112323355423153131,162184477422205975480976411516913458156,10385802025136883935279261779663853,10304672454427731124352693495110638,10385831759876785952599403114961903,1355841817540865734380164483472864189225968,1355837828396099189859749927566653521533937,35049241881443711800614141754645490,11106805688902656669872056209550204952920071155,124235667996806175365201220964949207761173017205748,680645826567266807663659115866879775742965,165506167970094457105011077802693893111,81853548186593037870064481060550849173017295068152,2684071619492693133029273639929,221259253493999756571614202,10749993766391024126037730654312190834850274300,2545513032424336043826134096893,307093723817714255209831422,20852783346543494890979150468520959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 336861558190813163508503433474571207101381170648549168177270980186339550026232123694128831590962764867474488465737306526768055079994767657115572148586161766955808048711225605293021012782489408548914491644227898590468740720014616740028983281665517751946707163721613959427327128890550213606167082598046556740769611098392736593469889541123162181793212612406652978334758788862631911128963207546982764774057998260717004601382489657133017940358153890346989593106742028529044633849996094104680387302122589893390947013905380982439566859212313473491302406800970168670091793342196249753982842065234047163997168405486910773466301812909561564313643018257114203131010120688298956463330791720585389717561568538028845127496084863343838190546692703262611210620441255163428079097695835532863349602372851960120028002114334853617401851393523038800821954637807175522950397953374718390359519248809395767345455043928664693721600182304290273494481907495588042514279451447945898752711227571196393700479570888602030187323044033483749838027576545927586502354863247353106402921728866037506176867851727782288233289751138095876707515346712796961081337657230600545521159215798389824295200833620700637843328822080268374807709257517513834076283940893894208954821009189298398643509196761578973650863140556818333916000664867912599744512218549672646318063406488584151963855302757777764436192807670306075847735333245361180608536112884714669497149929509647919934954933008342067426079640362235649173267111817152617964683302443472925809796824823275514429244300299424825693603895184519887086435424578860714592261583093813174398689146175101735513079810684421303855636769637990100774890001885587535413813695734165376000994938597133161843466057933637987824278598132769317802002789950204886445534511486744994830882803448769886871375310296054628612274591699512326365390970407804087812814281690395990629917092049355182742783240378121817280822277939676348798721024040832214600676494592892166520251750378316517436860189204552663387983378534239114537384273841245587897559329461995989960387637298995351470680175547983219272446237958782281871431824828635601827449369992861962599207869507900801669336162575571782721834107294775290686140815509255269460623266460672455789923833680113892161208006140628960458593732493017033586942343179796719791062410283741688185949803228631370422391442770030566565581202674943152812788595784235866267923814700319536014660594370318100144221366952171544748931947770744681014072380555866453371180268616987304575275708043885506354363836656763393814790580243606432199613769695583441760139150361727881246492448342032471966386275107238750167489014596768068218903898458737404185824667751940568713399409168185151929159846363468073004054200633795225817048709119958060586576952613362545977415036812715217747764562182870573517639701086851625416033469650943175538774403538403130190465160751588893865961608843810218094959738816247957675123646016805535847115374156141999195426795500679441973788211625396547927931400612599296009955663502904971832498718307086107007020912871961278499953251470856)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5149866562522605894808111790424899906361980267050694430933164512975877,88063681319886375398035421473069482717700607843414,16876708004474027545061297603484770,28558900523671824005096063351299171,1399410589551463972770074788902045019151461,19554233678300153738653375117040926,155536227834967902260249052611381697824,3109852884902137712962876284193,769322778442371271569734582609257088813480877350624552,90989360983443085162421135270770396731017501744430,286547594045664829887880498,10214906550055186811010843351581789183003991350,2367221859996695764190116355393,259947093583189105867464002,251482546468226288100482372,23192981607018043212710551756184091770567265840949843027840787309836431333101173611862,760327232875891316151513351374804436383948767541271924,2297839181240535336194228264396,28383337881392437607325350612272529355079610014324532988558931714653462014,70455412472758985807693058785398693375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 52063866300275266005423733430251738730717874922195010437119081407944282204847623475553158082301293612849602759895612873609486784190934160251670621557106087719122532051311239281667588454547014313742573511957469205987847994469008899396499679875911914736199549498000045530631336950194315294854894420317149492544470650547137971213739508329337904699784090432563921613809589917614611290700638416048196652674490447023989500803604942552580875929583799244313582963019481379098051273112502201358836892262191342382083411488037810788361123377670211212373732848119508557071926096994093877684036639364554874699890082602097298073156172726855967411649310733942964189365102756156880246001448736494755183131338928600612215430357477825094948671185214897614657031861377354237948427430934952201861243038529387036284160198682323958218486740730073739514664610051112789208785299747908501695793859560393534832401795512647987917851898861273701996688428343702136145438806980932444343137344053422070044963883554152187333866850712554534712598761529556023618249583889041099070997633256656315616387018343151994414871001412091177157586680816945962546547648423550222803607558402203232457341098856272118251448552837613141185970941798202731204621016984342772136382613438809793819729543605135630150250372313942386626976798187689177742968594332480739169387552917847543900181039130349578959034728559409336034961655626096430416991604359483617200061283461843263289877269362521684676673432806982897722696850929378214439493617478750921137155621111926363147031476096326343300063637247160163821895447852023523568860346573325346990327483437003524498400661469322909871674417436138509214827069866395562114248799650455489256319287559010271350824167893854387602226696859957710847488867307062785505544015323255784335629252992670131287998098300921322188609463882005817598295026401692880891439376833772778658646263865007701393023066324651639924213293825580368267941283933882272646696055108225092029520250859570417230203959609275742475523909942514910608398030273625964796404534865633146375851205351226330300480182491341501624949620165509808602313338559206775364942486437078465722384417512587302956528337095711453442942434037884936396846834075527293716877287428619471539751999240278874163355072173243434103472304639160221993440999503547335709183176009976289425420112788518647338058171472128252214055138776616265483260732286585905507209196554504099394805805787240357845528906329992427516215249758597098211387606136128676748108769923314484558452350355973398050047652142918003557386118476722447452857382919222489108152349452373737996742455097011444687035026335917208635020670673733137240775754155941948730803036581095571115928869110092727651850196181675283463513458746757205814366398872792200700445178057027641519556416095850113526372786807789535022474257465650854751588330505663005054628437517666466473626026409076814824169697278761835446964)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30911660040108546434440618560200226,2297893584083135722607916260903,28383378342703997578481675806534935626145954152290777904481105008600718892,1312271049172324015853260778115607385742977,2386991415660262021921964728110,2545513033014703918377827082031,1881894954818214500703236726580,2416739461273719729719708131130,2297839181092961383599183142718,18824027328157957710540156440846143,85372997568586747105407244614388655111685842847815850432601920,37634672962157171810301,6302292200999905456696606433417316333132378718064463486975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30234553328128669967084993015646320463800226830828456731493588399151160721771955313589688192089023039687396985502959106871148092231523838115017507739860618499580402849645646345987739387608550908153289497966099285108893243887360257845609019751443040773071990709799610359556377797433522610449084449145443549676395343083050767636150684904463663919958802529477632907859627418408780414780482854320286242335583117213173372784214569746125792982467275751591319521717381052875564100267775312693825235515917390519061980871650684656034215920597891755204272497699859854780596701483926905671015296742589120518940751850849038614289745745398976442263121461192656806328694709158050814142502349769678374521937161207350628505346488300610219022960755331752510482469972409329616843721690237371918180754860878856064594676293627237026880169804728013667419096183828951415098371818648454812439941493693115376727513281035495792813571022977602813139584163853984897682485273622842019216143818693066003317689870713929037838082801539102333833130574022444433570876111012917138978274540738981378235360577898450047860325198226100677646761865306869244675285900669850951768043581656632502371014782497560695076218433899560791887575707600334688692987064191374620270392340226410028014403665166287673389031049976229141481361709717820827911920744162403528152448959423690727500649840372030639790607656915571699215203539764923477342751849434136833262940596787920465309485024036750342353001928780829253060737283704254233878974405550642086031962279582776375156791364656004614219784381121881968044199709971196445276058454056052166265335811096059691068337622213771726064003778196786592506741451590506211677807262673976944568475693360075555487046838566812077044820941330677609356244689593436095536158178630991917230993423423669946684436278441055826217457739771216445951196390824947416281506943357894592325886400548558349590597725448610825067471346633369414343390971035789117153578311705165372173408183368374179530565114185673783978866733679653883492885841330928642340271114438048661062491586489526182339104804115252497768547667146113385101472242870155187461926654906790634905680593920096902647250529704145650473821783124136329594003222838823114786482689230954409061329579355873553030214136298360374956796341783050679763638728402289167853576216555673574778110639685636075448400973821941371903850231242617091952198156024275439591576535405263945050244817059001457738209662612725649637628091489376404955950081241569543103471557300078647587419512172448429895724369801034502564123842296200546376725666505963332145208227805999410685951962968695115274159384804534969613985456574516608835894611644108846640872180009347916485107066342147674988110173983696752759275309872424451266759573638669326330094244981179262436235491692460262504296191298212622297930929236464853097076435516363351621991600210583406573990971044992631503630430424883671109972627587073278)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [270830672514492581113634818,2367221851732320216593109098500,31288920815652421902341,305893801810840989211926535,14273859983487149430088510849008983804881051657,304675872952972190299070474,305893801810869588326653963,280497946928776286155481100,691534195747538459761721837817687379451919,2525699947904433569438148829200,114733454310287781233566183637665365503833002549266,379619974628471217819820051,388082455365773622042763284,85080734143383199721626390246577938459,2047347418577496177410013833326671870894109,11749085873265673355719667974988382040237341763987463000394518394394492455649900933954959712231457,212694653929521725426691159793784594681,31140950614475461435693,769334107756503947422177657397041682120982326498959693,34535710009978527064443,299844891680778949317239207,51629137975060916522983240666920501263534790492918973536838072,163514598081719703038884150146309431737,93912854890839459073798314574123215642346108101067,3464772801015015646883960658738029268406014592528047454753928403395023,6179764406614455860884475647239272804006618672314686513631,270825064560115206143386081,1047163324561580766205682044415816169602330506736296405769575285304050374025789779032438383103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 601442209878562016428182989336253770303966315177478022557113975203493982630657599136625124146132922370929211819885140129687959317044174387072684396847761179402643076884209036221104231207332018093426508033967523031400312078444609477980629987962044313224289907359860904276239643640754797209042206990546150379744018919983028643621112954773502136992660219310110274041623476503603487865010303209375393249587315192397616341677048991357803805704568749604200650529431404726570132538189147378799528909107560534088344744778421607612399928903440177673947357397712706507876625816426628934636859154269309773896627992372622648313340702623372060620290750739507828516559954227336500978460330016420669492303177382507244378251895582115132595633019234497234283282373276632998581970084312077669231461524362755717541697876307299354090506236636561737437710672666847115878734666717672489656533525674545818452944730256158243250578579989942850161641710551450512118568358153214837689834165430040715507679385976779927907207525715442872108473571753066921056664595562632431203928988741728015488392429646823878194743161651240628204700996433905921721634192126903147588188934923921822179939704574190871847268900026072597747458883067186149671380646607143975198179487065449296200851709660580492969860383167412037885778743349261042812631030837732019049573220028230142102109685449679382620360388294822092856480981820276857856847619975301929587742556682143206693644612202271193129980280991365611779317428748836772086818847260322912865396662008406005158678847669327351207082578498202850786251704149679126406055638644563053701667747906650070311617523221966244150921836924671612201644426001276789323735226439872037691817485656885930940053936237244896866072146388103910746264935813397416256637876876309870478217183842898343781138317305033746041918877214111030802984323753711856760296511163714539458364936806754108044138508720551946051141040426257257387587260283564324649627627262027668510061544011010620238448682666104180803286019578745180952001194056018930723501414024882435753668994947315160251993543683378520024092881107822501358336302417547535480044196608769040572463846421431660158334219459222497024124486037818935824604582854889057103503993097830646443875977009849019132867981920530100429481271115952325306002976729211649529539609465493516321918668211300595594161945518937901240753585660144807880118375402908158815470554477358161936524201806538556335247353859009541144363786106120168589298927311418960253352675821132295443112017165354833614614114622450707481824695135948168815495474422457223877549666714555076623196264433094892674532154945440671522102994965711877977958504921011455440425444604289026622414592981874106667121231856480712394521638302774615179022584916044412018179393916678903910103093512110950294126533009282392708217259756696200521194133995552748834765681778737902408724736032988303805874420631748435428640320286137043191363762)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [422945898291725966554457990746001076669713630246610529365292655299,422945898291684062014137029764804611067268780800800199553437311684,9318111703201818168067327110800233260182295745648647381706,3723878399419406447471489753804,3109856503562993133414639051470,696981373615817339209939120385329359102674,10304702164988673973479291074093779,85080734143383199721572292067951682260,1388518230497209830032462206716756895015637,6302379016025868685443376639790476716713886587738626368216,85080734083956028926662957472991421145,37634745028553745441498,122303580690350797787218416297498256091,2436495720818999346602772636382,212686865177167964631703080961911333599,769322778442371271569409965016762247696812576718365408,277154422952923298767151708064971563748,304677644146900954252747493,19148456745298885593097920763536102,34535439787401395217127,275661653156333624854225640,19148377512299782606586272462283497,217632771164993844606804714,217631590501355115576173291,276870579048012423661757164,291377689027511957927109357,291377689027525152066642670,284125167181539904188719855,6302379014198144210462203828356492318524172175431483433712,305886127208628989461930737,228513546407555638888899314,286543313968674341890958067,228513546299403277134340852,228513546299456053692474101,226095694660222397296550646,6302379020410373597436085394401531214862735646706423997175,6302379018218121141439731017096003965788311117222525182712,217631590501289144878506745,484805817913755934927233791,20527680413850899033391044995982082,1361276362793781473747503820815401435407107,34978161645170424455940,270825063190952745406735111,3169277630613869799247730156297,25962752094399687247816815367070479,119639607180137822701957342467982631698,14604345177679506323814398453490451,493268299551892628330652436,473925486438058561535353621,479970115536131707408884502,484805818886656615312401177,470298709051281065215927067,475134412329739581914751772,3922011667190995828582112469789,14604384796597057030252070629942046,493268300002325158835135264,1125492186106738436973779757256653170577859535936561954,119640824184120654511830176707556909860,65773149476048716942665507265016394831538848801574,119639607239563780586081959359192441639,119639119946684946196362259392931210024,1272156798371475146791446873760054041442372790487786282,939916554071118103948391357557735611235260207234622251,34535439787402737394478,696982703574227449403386313962003513516847,83086567492464192736482694372107756337,3109834742898240070094595466058,10385792149422749001145461331370831,1257898209957242648199701635928,119639607219756739662440036171584512858,137392037957820189204850609554759489303406962287452,35130401235250242279440972948349789,6228807262923702725684451211574159685970843196520866128737,3783299521305050683868794790754,85080734083975371739830841334800851811,33945864616759575323496,304675871025422751275328363,2387027691404276323179166311276,308303683645916501410685805,280504588657459513487663982,379611415068972046080713583,3486190280671449630952771199856,3486192698523052831414101713777,422945295910596811450610978586072896500844998421267997692143772530,84415795379338190888828010484122690419,8028959808327174744519808304988769243594957684,301058836456188620181382006,16950276013910804280271629165074366377573131130,65773238679021534317613046758802122864959142470545,1312271049091194377438654096397827611173780,213351479175094277214083173126054519704,10304662511008142319449672326226841,119639607239562571365114439550664713114,46773628239752292383868226116718351374027879916445,3783299521305122719464814519199,20284846164661568042922043758977952,22888972637475506885129016962081129290371401018217548439370368217030588811497643484070,30505942512520507678364206554194856,84777309904430801748856526262032971983177354191790,36602375933722696131504,33945864616759575323571,16308909497265271325327865197241268,36454369571821546251190,11151407182623355852711282492927264405130453943,28383000808003157293115762357788373775382277734548485760540306787154043852,232516082960643964912565515124880907263937109902753220894976147999799634731991,84415795418963152478354731942804235225,221259253475963364070368218,19489302076080480916655206566655749171573116932764620104943496869940647381201937277936,277153449228913363789198435318715556852,206279397239521712929243492342227329767010527448789129590454824264583005119486,119639607239558943259490022356053074943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 512184328208626734102802688811849261673089263727369947406871103133756425571615030186370441948089542065096987000483404602644977119952104245255392051323982220378207529488779211178450756810511993765942920145857277548971405420564377020462488860187943180857053404743589866331642797705190924059344737083545943286089023192127583591892583035773612534148964262832135474033865893861676538090773473339124489800812271771083069515430369970340737267716672864559958055817511593357887537132459760009286666991199616612574260916075647700889770115810532668280499937550172336193758606157163579993780373445848773918697958650427136446772535051683837448379189732816669624735751827057836567789939734754665030173222431637706513996600532396195055889544626200471810283343731147682853037672528623499264747948070819068633156677254663898227956609541944253108314162840464054876382017811748046510572932132814403469857015168567646037923271240327654154186388063120990031908772610228121994165127010902864271368517527823072897933345441544864314292785324433473871118879807471890266924834792841757806086608519903564790263023657592030882158183685436232453868874166975217063472099803161144260704013115228034156170902932519190149121519793007657900353993658548172907841912015877122363251941277270854519515619914236806353138065876076626575003163213828131922740171600525198271677027929316202575626336505608868544330821616537676477772185902299732531880671324847107842820972346053219617774686611813876249772610433184775908524085621477168154314721710932292872024695661923837509388583436891133285939766253283436302987382931085217292377678341481719886578646787301386675177601004180158550577914930516928321392814785166328141902890754010145139571889482826607374434592288522029545754937066330884565850200220979640050770556858111579546031883842282426723157134743820077624994816135452230466304299817689337573568023720817914007821294810457316469737632807362035087285946345971062551660656343741684652762440789020365668487561322024058249034355915835534633539050032560364696075677465444867210371034640987528593350962251525093973288087276736507301723214269806970155901981354474257125215539961548888551763043300066197124209897055172324388537548209309039681196163540316414484222063632769925571578555234476705736048596711612126019024215129655952958184898004928442962702326607363262954718864263051974853023938259447384286643546256392447113136782957849425046019386864956213474620326343978014022711566445556558717744656048394299337278377982115486977702949320908300669959835491783411775930443673446871162020732461926111736901180164577480323216176724795220451352162173988319868091705572898064016330790598924390143137206889604707299551098503421246520572558195966768280942815888885013951269890554022330075322596261525727696166836957160609345923078679291734325808906667515670175814015723440407012426402333108855454260812238965569139589991089175554376317940893384655262720703451121327911836292475546407714427211876171351230113751093217953586882267047553932697807251334869516978196141323763497072951807080153900394883883983734422672908154231435848108850832726876643297784969015305115295495417533209656379716568540257699470325555063842183408835981765565450403472068962368908738141699907356981876020467646176580484513566602928607034707534745615753912804482078878905992408071434078904133880091465615897412540)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1812561849104189969186604655675,8028878131253301111266975606931355964172870871,6302361055265444819949327574141714095811709529496136623322,34536232493508411925723,43204940484966876809023267388385043679,213351479175094277213506707967919957216,278084375564744249730278625,5709682305021128614982271691762444252172264681,6302379014198724029837365624558172247199261032830638925036,3109815400085126236027799708909,7699796410950599523878775613318016373481232774391632045294,334899016281541917263668463,20203548128917243413118398907426036,301056475002731206907929846,138254316570434262630455117794199872759,64482802996219972035335932492493435635477141685019236147111173,7700155609689440388394722059598271432206349198184789484812,696981374102783342633197795423546388784398,20528155833606477321825822455768335,307100217990371321048605969,1546383988060226767777027216410641795786003,307104350061043831988167956,301056917670473209688499478,270832296386538385075479831,299840168900026480161596696,32470161148235592410395,297423793991242603572077852,257527765808051205059519775,2297874244812247170029719921953,27009276309303088260387,51628377710592687136760298339618486805747628253874705333658916,1532010710566140788173540397136046421007917759010697290031661904717246014346603008997026735400,65773149525051371945822600895695761646118306587946,5068986698014564051998778732604825524102582092312338803102451954918709,85080734083962072817891212690069267766,281713513648315030308529465,153541249927301802122154667240429593914,217629966953473944232961340,84416120086082913803378940003683935550,25962128094038380723412692422665535,25680714168521618990401,3763492480381408793662777599299,10385851615280202795499763614623049,310731571484851148498281802,1812561848071064210291241395531,11330134397353536242894951308308949962386449745,132938216032259360379040137936029492584,5709682305021128614982271691726413256130045289,11240621053782447811093171328805146005700257130,310729210013379337523963249,310729209581033773296395634,310729210085436931561891187,19311191453972049817268203862762868,217632771164921276839372149,217632771273007667896264054,301056917057959455809480055,308311357419375963055727992,308311358338121282155586937,769333375756538615977097956663961761826456654641538426,310731571556908742536209787,310731276336945969145455996,217632771273133028328220029,310729209058609619451651454,217632771164993860713194879,1399410589633207689896656484302946316199296,310731276336945969145456001,156199705988202321730347541808031606146,310731571556908742536209796,310731571556908742536209797,310731276336945969145456006,20528066682575227219872208423363975,133602018644606970035134396271219582344,2287990063621350798596215809417,6302385002336575192824388301572991044161856873561450259850,93912854798261387217682684076312884138372794819979,51629137966079622158900591554816261470400460126513552035849612,310731571484851148498281869,20528066698296133391795982714938766,133602343212698785314453119613120685455,121638966692458339555618647186530248080,281711300039026185162335633,154205377177080378876087435511935411602,121638966692458339408044608818840479124,121638966712272634476972149322997704085,232513542619161864545204325235002402591200090341815398935956959081498659431833,89892565596960054469589966178681921669433193538972,136260474646092411353457227679739291059,6302385000508270849462739423314013319392703572294920742359,20528096412484591191202863882315228,6130718568842404510864168475179460522307003806858438157791,1355847134209004356969498622647131675698664,10385831787682522525606837301978606,36750094003724708783599,3855733150837296814989015199268756131333209322761985620729145791686135,19959772941322317560554425866135032,33832327020620519869034866661991929,15173054945381439290941269826217469,154209028020712555605008544734823982591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16504960395181235012143791665394609368947213514678014285882423788947064971048276237938119369047211440629332709358035054502324434599049377381043329225143598013087095472526379988509881827665678101144744866814283736190414158836533702913173674840563665414787253623240482216815369900063208992497452348253053160726899983928160640167151530442621116880851363865004106326823545095002782033477746689226628205838400541933167922053264490642888650428490470790336874287554765047588508298052568269467807991931887205404308446692541434469752010369316498561760485972305518608541838993566849784977819892306302415959573905523380105161696603673979538427407639791187250855318224431273998185255891379280781493667876499040353287078824386869349403002604675630375340029374414166997089313079079069173740060241310835742592055876358187602666177916941107319498789368382324398534055442767193103766670805911455274789172008543781584006954116152151737915544038589684168430732720808960857874918476755345630622626482417597695257545962810265924110938410277992147553415456620220996135511675597916585135240198234213408069717284952351315782879508441965951125141648214981510749038762051092505202752151831076062467402610636191538657773025784459042938314186127095890308158221443257623026379154691036020251090568766007279959422170591434207836299745956304614856556077304698514198972537338902249766916897003333047057088425254366666707788717179531591412244899079221234241327855790537464162044952850327408920877919100220415533345562722281250087497730595973680758537134333291908401181313643415649783476704837455902265155794739977249753423381818248755386073085174604670656220917146319940665084996436652620556580650527627368115649790278788880078220762134675338644561421324275810315025841900517188172376153718947130165988970384432567347852008055405244515590109091959492651790952360286695373518039368436151170905820504743266480817867193718628875390932887473104756344240760146871411987954090156674338562675738296056121033869289932485505827006942673755455424603478683002839456981054824674911358159322128196837799964041901433260679108943162878037409714054037631043654420644420816449031039940826714001846075332769043199333420215930792919827276357997459267721952775393298332591240665436958050993676104816633673418931494920451175235728137432921624463617750204081800935112087429964795846128467095383136818766733027127208920716013732930237215156588664408198854243899402151877260528847646868071460231202335448277408860297878091042724371286522142231311969180588435858185308466436054015160485389892591457610666450424079901764566789166674809201555937705839969368023686422969410019874457791091019785438806036800162438907080815360028301911963144729070666681348732017856305902161626357239905927668374984507858814182283226521398173778404399971984662500769017624914927811512627156032047223693202510728857779143635724069837954517356388498769449136021529982802464959616086409558997018360223977849494748769909480086618154226371032876968374759533954325489651104572098105790527445331349109152695391884317273853593244663346703510879023266983156204288741595848232909421948813758222049195038893268977147523544973480276713119612422494237217839684085199672578326440956482317224043131681717407002402388012594718757112553)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [18580509662314348166925742304011776,163511271291118902777370787958809568769,1742365363272650388691863826115423212905989,2297839181240535307601554089932,6302292201000083878999059855880712980385923450114291967949,6302292200999905456696606189592589375675119882799149918160,10973213573847662899119868918296117610507020241,696982703330798934585419044165379387533268,14848506675116554884922280083072989,1246916231365010988469360180263991117490142,336095398351193232072320991,715448905488476604895617115067945632565545072949077985,1399410589552058220257149279911014706063344,28558900504329010891244407591282673,217629080518966488152975346,310731570241734506041714675,51628377710591225501258597906116513294379518508397408440723452,296216333205833988365006004342067699391007648439023056697623947263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 674483187095351185150265695898830709792593706513618168583287853761466225696487188292759617184955059191669243401467027065463124211071276972409958430654069311297343740302643856343049533709165979262191457702594416481764836474704118215240123445841951217375753336083950998463536553730640810826814895996043900402549989122535147559716586730278372457643065041383985487850757429082140127138463008124479342203235414420334845769223024095304436178228973550928029124549421339315624528446297405191698675712182789903890792332751763705940574758551679230212874499393732152229983840123876278754094436669946776611992961016722771582443929165334253073697868507933725248612330056580274800728445868683777287012215415927366045055053393425424962401544833850837733833442403288256861655153789566234921563488545884410464582631302774516459477440766197252465300679469936389844909124697855651767863513095816846148480607904236782818859198441543659106094143170635692032916117964697729706884851415646494620871394015083851141998342389632784636812932324033688571477622551883397077969393689950558487415737713911506261633234546352149722972929742155335740143616319585360612601125076014121176529119782066625449242696082261354421696325315235934366863851351122594431517641266811878267613247800137324844438270280007529591578888827199462894083837188064508892737089846594215775541666473017141516887986718483085105833749607119472528992131008535996438301907077248167253294046419220740411106559461385159195134555516847652583541458532339115865511116105225574532533870370892954327058316627132274938006160448138387998765326308729626265303536869312035636572339791215885266417392414287958690212980756732152097586822849467796007142500086651398534465555253794870893845335294441471593525295621389155589713386539518790152128146327891778697145091962984773357313578788512840806661307950703647082652565311328731911539174265195741244992646230594395985623829430958121268816262423755076438766170253913418108859229645866445596074521676250039561432921090483256944507137634402693395568587151920084892927521046829851345763426560689341330913301381559489647720422569615442083878393106876797073406804068327668597787057590704454239128044192042930159303847242781078292344427233913157668468794942817200092960964738808232451549493088038677538693578622191201655307191742730618900336390636521556301131124259583821265505224996177824508634102026709017221259571343723150138770553063428041312894248053766369011089357116935747514474478979062263209902444971300732408970313127014759357536562072197537962254284599438156198576614761159628522695091151817356396248236083944523297576983190808913651103781093954347822982751812324408633119213654326386328050305392364560569313286194013342407650228943970507203281878423725278481099120857197903842633139648697110006200539182522346146485891434691600146903886071657385743914212)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51628377710591225501258597906116513294379518508397410856642612,85080896392756504340557594810496362680,51628377710591225501258597906116513294378485364613100392589537,1339477687708920035526134753095165840861416,2109692848188520445645028600110,769322778442371271569409965016762247696812575644625398,14604166873204763047527267768084983,22717497208995884089878825501665785,422945697007493949861245970122753755529115859802196065732107610618,6302292200999905456696606595676631854908089664678931638779,769322778442371271569409935253001632574657008805784060,6302292200999905456696606189988787008055111363517970557437,769322778442371271569409935253001632574657008000477694,51628377710591225501285829138048309402677766515856646534507007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 866514935678865326913283641223024534824249689602600161009020222213700396661398697728998643211257832933935849457955742516865492144004555301772096910195609969848391841630409972919742177585610418961076434228152817740681853794619674345508274094382451445397048266683636148206168061171903367925583189442990698656612833925651887247336302097680903313356881133853582017006369224699803454859074615547799588575376091747985357787550715822406989079214435290561027393160578456730685323596858206368532672308848015707980448575815205739786742780516586718207937530100016643236405946197343664832522757206308396708941660072968004316677477105596083750326427471983975288237925554875151155133701109337141005378138767510424072751499920100601275013665000284912834369595822497148426592875484866622734927370617350876220506020410951719080179556596139793803433319417460138429117105331252608146161445147930932833175978620717662407832256497161896906942393243983989903904421224351979105006647817594248204713702255062694966819322277916234944546888595158835110621717647049297844595015198770629101309290508369148157185051039210405601064470161153397458702856674475641194431081136346815171552178440860001105616282901482349773229313748512339566114003796670035566550418065276818108873842201207271973720547168351394559971542599397374216724351667251291507402478207895015316383527471293702900199248579644363368606658152946371950892166659874883898494594805503603918634124962263490202250641527207033528499656257959400748789626646842976859082659955588275116856758016723584927709828187772255391660046610973081889928034584176779095560606840751977127676830679765615332341247713457191975484481187506309871816975677681548850509403082053042615329853506889643564483912907804956728499728178380206473266376507789821286836300263170639027408941294237038271636017082851513281864928103909588054211097373389638050922051584358826403898616211491388235989473949551988323158775495145683411643199772631978011598417607780158925290383377464044938240555492703700523757362486612951534693454246786442699822307872405707569914035179491703632655293694480476854313388312677017219920394811494316153006074525254989424992596776404978281323035289607147116713431986403175595446965629431083326095675067492146884269515929173695538565475717994326970197215058933655725721263430004945257019764759140227012542509371053205919968066955105784046569487195650940828412405456226776275281421108323668997438695274348603980661161144236809911220134278857983521469100576341751626833466304634272287533427943285283407632419899058248947110822164833384054113934335371358596453583727974983051109081914387038219786749267842677308868373195163380437544195480031237787286299621870549106827425605451299482577735861898929000380670635022334880803364697259777436396916783667542383894405619590131066185303535619866934501770308098930291984213724927025)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422944692769391791617571375647375660550329510163181943525114555157,1257898210547538438770956184342,42186938393362246566712985125312908163444300713635556264994821502952975131,51628377710591225501258597906359902248314277605575726398876536,31585856004691940589213200120855315382097600611180150045607072090540157818,51628377710591225501258597905142492152231660194362365475007355,3464721778320697911757295075728591416090122191522523300567615577959292,28383000808003157293115761260368691666654571786464863823475776879118429053,31585856004691940589213200120855397061831309776615453501472294418988444542,42186938393362246566712985125312913611284511251560489272546711562512935807,4314014406414307530466028724357190473769993006552956794696353247570817,422939670205163319306310434048901374052045174597695342148087360387,290413231791265024492967226603360557217327379249796075603036038520383919270789,19489302076080480916655206566582105577261841586561620481804134677135010774021414235014,4314014406414307530466028724357190472714842238081225950852277102095239,769322778442371271569409935253001632772841782568201096,318456628403427540572113324535152159900532562461999607985569396520408891435915,769322778442371271569409935253001632700784188530273276,127827189809801898139027258446567369242773152068974262453108451458482704815514462689602559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 73595111131690017973472819196699536851578212259182022863684182195843271718366881175337729584027796294547536904874541893808594054291337301028193002303211039191433520930893585313745315208263441563578357563175300355563207174293885415793468293440719374889409331870629627052333755811897014769168502575140012346430056164175265124120097429792538406772264877229339916810562449768552644287977710459765641068976134093923614273902459959245470789516074521354757636658619765740882508999510749077501902808591537759862105903170511102459926503425415133456588509043448813412540191408120921846577679208792691765288508760859166663843384503930738546026530874460004759307277199360601509059534713527301901708083137604213287564626700780376062250526104758531876612165358110938373585736779620154836021563266913099920501221900791855818264195866086938919152385994066282682620943199617476474506606096369385446762048645990298112132567061064403892260742986389234360752267363580876311618768464469950903802800915373903012003775327955493512551811256726995828041055266792922202049040480577585510040786477701130026158304933582754496411418734040420004668703666986560114302567080389693293389434031931465861885289539119473496434319647803575043099577106769105088305275478543397992743309097323962501518744583105233603365151667203343307462591490718475611576169269020971333641425804972387798673147899186265210914395615677508083357575163541319371318775816269538629900543327447557446636319370992808274467144176765093333128161942444435164151420030218467724718817293940822580094291207670915275730387524606720112808381220374213983768833994610010211310085262551897876826967220185594890861304163400538863739345406058706438192467435592869011914504128539577408553850349376355228191635705362290122958307824883587722157052631992861937640968994238547766973879269554748576366941512508443487076221330355116161557257641520964866066855891075948104258391950368321252188316852911712133482773799055258220666348496186389853614687441558733993389890248605476300313521481811293756304325805872475734941873821840942731124493510147131032515083567102119083352821660805629664031828283313216105408568647464790978795518640178692542903137715583069168093872790643151883491567744832710065314506742338433818173652075103180375992573062779567370633846484074717618669080273427855542270655018455934811127740661606503505395052440034316958434153432595173948625312102884481941316356887758557893358087087678207024341440079090876173491290304545953028181375481888333481380804124419245612971595841057066936493932621877826162399380499474144155534454836540449562368757648413529766003436440922846692084613953865368362268163951216425091593567749722782256405177334201510554313256066864569690093336363773893209532241679245255150170726710048413002629839332878313482708978598817639654305363985802004795615872564317587226679124818683959681214056107367501324198292626441293336708612433836875423356258745004050003377340433565459874975233190892092386993704556074)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93911471977828524361500236236938675851398560525696]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 385 s14 11264 (Replay.Compact.unpack 385 11264 133990882711806907516584154416660283862483095986871453748856788584960851193062911879335635834464132832077397646955508869866541700056999768984468503599112987128931351789789730334020991256028799261885810010274579509296960708799508798993179672299285379130314604053899208038981235291833168286786912016440374764240187625562918480562156321172929403509899616217584144817329923824621691653350625416826479554108175649007657567260307678915972868731612591618874161828164532990440674253765050645166691249444018762365338559177544680784685472935550891723692176604999980109063694007577935071167050246479135515248553845520233398140369483207837127130908237272802359623777594133087878956313836724029389034387693322292001862041434766041176540617930808169554830376139337572611698697803547734478473163256249699367955136869060711332322115476730658274064499560263543713603940165314777415878168572652035102516236551414515045061194826312293773131287250530496776517732358550302905428036423394043436217892844548172736978917374664778128050987542971459439939200708683285164834063074829292167263141644553495728598516676757966458260054321686255367886474826641980651739555518438195856461762072600400338977405288483970934526232937225053619024036188659084776472731715567751817963287500424042588158547799162633933149596209500539506946298499507705688132385044825978747170714122607910388936685944014239164216985039575518616775917546732574030280306196178091229892195116024135876508874403716016868188141719279852465109363992498165683238590844211597950097720402150561590099046398731593209196974342300087891931268597460188464591102961159762130279160390943961530541183136370382116388851839867114172001883190025446775077898710679854679558952259935055963164785673541426806313352033918040514575635900416908506408634278604935683696131644561813113590859769723899800270107990904018667090182143273008851577290686815853380350342506062871187142957545417510149762732653417583420889303850029774779874779824075828839656155834668308909489038447042093116919433454715703384327042238301977965505382873938803041897764682304891992)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520583504755677486722876095296341514887856864869402938441728 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11648
  rw [show get s15 11648 = 231584178501592337520583504755677486722876095296341514887856864869402938441728 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520583504755677486722876095296341514887856864869402938441728 : Nat).testBit i → i=29 ∨ i=40 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520583504755677486722876095296341514887856864869402938441728 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520583504755677486722876095296341514887856864869402938441728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520583504755677486722876095296341514887856864869402938441728 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
