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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 26939175837705) (leaf 44531361882121)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (.fork (leaf 105014166282395) (leaf 88521357582479)) (.fork (leaf 105014166282391) (leaf 122608365609119))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404677)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129204227498147))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (.fork (leaf 26941055131661) (leaf 59926672416811)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (.fork (leaf 103915728511147) (leaf 103915460059301)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 103915728511141)) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 26941189349391) (leaf 61026049810447))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 131403519221927)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 103916399583387) (leaf 138001394393259))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (leaf 70922862534705))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729796874311))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 7181393995))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 8265082710607389065360))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 121510330785989) (leaf 121510330785941))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (leaf 122610245099679))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (leaf 63229100073059))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 128108474179749) (leaf 134706081079461))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900334283)) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324327) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 141303419314353))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358953199) (leaf 141304358887647))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304224751857))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3277079)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3162395) (leaf 3277083))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3309863)) (.fork (leaf 3195179) (leaf 3244331)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3359035))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3260753) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3162463))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))))) (.fork (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3309933) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3482023) (leaf 3252619))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11678048302))) (.fork (.fork (leaf 12483354682) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16107233392) (leaf 16912539772))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12483387450) (leaf 14228217940))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107266160) (leaf 16912572540))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 92368640737296) (leaf 123154966773776))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 123155906297886)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 102265856147496) (leaf 11274936360))))) (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 102266258800686) (leaf 123156980039726))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 15033172047)) (.fork (leaf 16107044943) (leaf 16643981391))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 23] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 46 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,46182978195469,151736094461966,81369497767951,310099059052560,362875617185810,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,367281180872738,376077273894947,499222576205860,376077810765861,393669996810278,499223113076775,499224186818600,27651706921,57720213547,62015180844,62015639597,62013018158,178140481753136,230919187501105,230921334984754,230917037920307,477242008440884,442056560644150,477244156055607,512430675628088,512426378563641,28725579834,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,178141555494980,178141553659973,204529834561606,169343313154119,239718501879880,459650896138313,486040249208906,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,21745864785,25503961171,29798928469,21206896727,32174977212080062009432,208931102888025,208930563919962,477245766996059,543217001664604,477245765029981,490439906529374,472846644777055,490439904563296,543216462696545,208932176760930,204533591281763,208931637792868,490441517404261,486042931925094,490440980271207,552014705430632,490440978436201,481642737930346,552013629591659,34536448719079703908460,244119770468461,512434434576495,543221297156208,512434432610417,525628574109810,508035312357491,543222907768948,525628572143733,543220758188150,244120844341367,239722258862200,244120305373305,521231601340538,552018464051323,521231599505532,525629647851645,525629646016638,516831405510783,552017925083264,31947657345,33021399170,31410196611,31409672324,31408623749,33021464710,31947067527,31946543240,31945494665,33020809354,33020285067,33019236492,26576785549,22281818254,66311590031,67385331856,65774129297,65773605010,65772556435,67385397396,66311000213,66310475926,67384742040,67384217753,67383169178,60941766811,60940718236,302267762492004626020765853,274910391472286,266113224183967,266113223659680,274909317206177,274909316681890,257312835670179,556419732115620,547622564827301,547622564303014,547622563254439,556418657849512,556418656276649,538822176313514,538822175264939,538817880297644,279308438048941,266113761120430,266113760596143,279307900653744,279307900129457,547623101763762,547623101239475,547623100190900,560817240772790,560817239724215,543220758712504,543216463745209,279309511921850,274910926442683,279308974526652,279308974002365,279308972953790,270508584964287,270504289996992,560818852565185,556420268658882,556420268134595,556420267086020,560818315169989,560818314645702,560818313597127,552017925607624,552013630640329,4107749085576597707,379611858025047785011482829,25962752060549764298613802255945935,3723878398533908715133967536337,295012731564574974149791955,2525699939344351588941450088661,27451673835331179581658,295005647204103767823323357,251482546378130106297258207,311907879299243541086212321,23909610725211147210978,2416152804,4026765542,6174249191,10469216488,36780085482,38390698220,40538181870,44833149168,3490025714,4026896628,7248122102,11543089400,37853958394,38390829308,41612054782,45907022080,129756063437057,129756062912770,402469848453379,411265941475588,398071264547077,398071264022790,411266478346503,402469311058184,402469310533897,411265404080394,411265403556107,391706724319651455163306252,31289353326164871090445,33650536567599693697294,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,481643813507351,472846644646168,481642737668377,235322603573530,508035851194651,516831944216860,503637265715485,516832481087774,508035312226591,25962752060549764190503219527389473,2525699939344351588937154498850,25962752060549764262585005237047588,110874169638,86178107687,26714110299565811962153,2476177510334501902959153615146,37635807919851809476908,379619974628471217820340526,379620269776376397173166384,257527913381994995692802354,2079954478262363281442927644979,2079965361398734984301899256116,276870726549865660946780470,111947911480,110876397881,20203726429766389912307142815322431,295012141304800008190693696,114094936385,461828554846805744978694467,2476177510334555939557612818756,494455678061052546466844998,23041778044314926414897535674814793,2060145022143449308805405741386,116241895755,116243075404,3733781910583041524623104545102,301056917940763964056211792,291385511383846930658562386,461828554846805749273661782,278084965896596592349352280,31288614639056880046426,3268312835528038054057002471772,291386101679666085457367390,20203726420095426365493659035701602,102286266724,113023684965,102284235110,2436495720376259463441191375207,297423793991242605182685544,3733781919438559667069225144683,28042366043830084112749,229723062631056051436032366,102284431727,3773395991840173693419877044592,696981374102783336584288512231770890441073,110337495410,696979375635865440794415236090395668844916,478750269027835068952154485,484784271504135513069195639,102285480313,112486027642,696981373615926277934134157719443315626365,308304126367774272855937406,162185370026511246986551563982979010943,113022505344,27747218134252147839362,3783299521305122794240196153731,470287788290532664729211271,67797605706495997883648211980384342412,301055294375075096216506767,1992894264339822927009259099388007521128851,2416744297419774144189433155988,3723877189608053071708579172758,102823268759,461828407236833154376339865,3763492480381354750471275680156,10304702164991478401066422056653215,111948763552,301056475002715806500065699,10304702166201142054406405964435879,37192671763905632932265,111950074282,284130628156466261864092075,37634727005355653271980,301050276302176920407773613,114095002030,284125610047548079492993456,3723878399419406515654096589233,101211345330,3179184781248341435960600039860,46773449806549502104435078530350984275945695023543,2079960525695456527984223687096,302259054529800367040696763,34536232493505190302141,297430878405763610013012414,3169281252668854067275066937791,2436495720376259463441191571904,2466273982050450724810612576705,36749283289814641971652,302259202175839138057359814,308303240906033336071000519,37634654943360616010185,696981374102783336584288512231770889916875,302266581756288516842918348,37488324078818037895633,37193104116044647141846,3733781915305984538622387294679,25962752060549764298607202233389529,25475914766626949163754738743677403,23041728504950476403144989771960797,3109780340941191454815375233502,308312391481982579375968735,301058836456188620449812961,3773395991840173693417729036770,70456386216624323759461067773664432614,23041728506159402222755218484400615,111946928616,86177124841,115170382314,94768239083,461828554846790351815905773,3367340786149004507199608328686,3783298311641415349487571767792,287752387290192786956325361,30830520495764186554687255288386035,479948568225676996370371061,70452816175774495827795735522111001080,101210690041,479958604479581744309408251,400169500385016218778800636,70457359891139638563532955323616924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 41159397702630740952777347147157706167662798876198431624430956434878219023451141857687070147091062602827628128366512509044159958483298057906332018935575240193489263858505145905533112176211305207843918309800854033576263239440284315918296000578323642286274219385298256332825712899128462305779937264521898322481070067274716647571807927936026098657346489356595145551527681806871392271661332954020851237727618071425726071311342750076708840794122146998080320585374710284160946293212500541705462817836115804107796682321083398069643292383633692089353418626976888504236435799886449949994501242156900561843621101977150543663610250517006146830064251019232839974503479635035548864338060112867690887222651229632099812386755395023820210970249335750072197188934183715474704331156979159712236687515871490942707561794233504725064496182801826585190779519094390063315759584833212302252498518710045350739760155211577696185260426534547076062752300165713378622850330541931001762432446326745031554431175995007230477957804223321795642461286897027527898144402803933989760949641122002663292874589667433996957895076263114261594459463814451812042934525345441169167526006630760690841631527325559049636708743321421911742841194704346946115487409666455880473229296120480523995474886627502208524210847191235924790133850099537529960683868792164251174961787178893499458928190295744924570168147644430039058233207980603668988683348625604425998452959629537333957691857584964043266340040818096405403083752966352903200214784241470146015874616159822424850928781764193177906956827795620078993084584889654775556500248326573311392620005699661638770197131074666324074639409763495699451152548199973225347159779455845373857134632928109389624397116170763352068600357092652685944815823934514633629907767939967853399849109435759508837770472397321782888769793928435087077784812833254247369509568064601110435308240651101540782792080836282336120350892479552895739041904763879384983175291855044632949963989869131780163344424373056308312135461450247597467456630078778089923109445798124987575516697554886342930524768730293303380556010932711450871504356750162198444822843682569983874216775247255180391127022110134704679405090862386528663934611421112303528125479324864182252453460365691517148906999406658175621974328279217309054616698189557535620372764115527694733931032837662558953471140937034182276087321809329304152176158614697236450995851406741360369285006567490310698798763354079392194651850097893271601924721528658903057579204406489116756959139060565247297768773448041742698796604818076996590722989632741754906974177182810920263021501516202120800952929066213167370462565214736820720795819197100931010671274314128784851612027615250750921166782951800624196149821664841794909078889105467917261726198717727398688643652628804990661306580791024836735229704971453211960993645137183749983328427780087804641018519088070681667308144616561844147462545519423445644777390513860365460618604717931154745103187531422833505874179465280424989821260488898821967361907720253550967606881596844754862078962476835446571130131357046493640952821761088846499562874237666445515579043643935203795836830135963919465851729152365894265314469832159959338881871591970239075954979669628322613858321824790982537170342393122983686203494691465782566225601862722556328285250496246239494042080616172356460264323749256601833802460628603936861875119622049030273175336522044548296033619619829752553771741381613971834504298942744199869347914498085042393212477322171442265251860698115078064276763259787078788329046007859929433664127660838688929646578720570895434144465504711000427268363149075815673574611382152441378261952042759568391006326842246264343116878863668281118975625441494279806142334675731714966648222110724918928855669857710537093732250190643889418374564626981013148696717030407767766810430281285965709162094223537327645835848136114906383974226388078533693569769670932558701174196141730001604130347320827335235376867571306774490200055594162786897778517662252593325621951735877529470684096789366187473347778507016592695596938312991933309058159265731161768871193874917614714797585924299951344156699316150080046008575319685444001943465282369283243048441208511021249966002576054886842724256282403081976644561802521140023252827313117064931553596198131633311425068352322876234478521101882402619898014165618394114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [110873776640,3733781910583005487027845075457,308312981777792938081489411,302259497341767518455140868,101209510405,2416735828444972180940004954630,115168154120,37635771961429442105866,2436488466673677722497690833419,195868859424670205243167244,303466651661380148934578701,3723877189608053071699988222478,2436495720376259463440117633551,3723878398533908688737902826002,116242878995,28558900489821458297999871284515348,28558900523671824005096054492926485,1862074615562820714623477649942,3763492480676610742045980365335,102283252248,3773352469772257303686535320089,2436495720376259463445486866970,257528946796050270118351388,23041728506161468258095874416710173,30506011840789780536692826153062942,85080734083956028483959120700346536480,3367345621852282965716307153441,2436488466673677724694029636130,3783299521305122734857977958947,102821302820,696982703330828645146361929322973008728616,696979375635865440794415236090395400507946,3763492480381408725488492253740,31289353326164871647789,32027223089113253712430,25962752089563983969367094224261681,3109780340941191465814249509426,25962752021863695313034906650448435,3763492480381300654490599133748,3763492480381300654491941311029,25962752096817538850997489246409271,111947452984,86177649209,3179160593728676871368181158458,36749337333016075899453,257527470516024240295744063,2476177510334501825987165655616,305885979580639835958940225,305885979562621034839183938,305894981663805400258056771,113020539460,110873252421,2505867511273465499942878843463,295005647186089369313841736,302259497341767517918794313,305885979634683029876970060,23041411592298500866392150830879309,461828554846790343225610830,30506011840789780320504639868670543,2416716485041508486718147039824,37339633152170875228758,2436488466673677744486849548887,3733781910583041515824864039512,2466199027616526871086307971674,116241764955,23041728506159402222755220095013468,163514598081719703039442570109407990368,305893801864919384413311586,34831632655246777520740,25475944477188039748974511996179045,3773395996563080669823899800166,696981373615926283982748220930853237166695,111949288040,2466271563903663596975080739433,156867484428278604078075700368811659885,3624823851101936661010415194734,1267801733813660860311990473344,297428516934256594264887938,696981374102783355927101626065837685215876,83086648750900355681845256572353122950,287123632921345234632269049637967237769,691534197289090753966468613826046449029774,30830530401702795198825277953577615,489630011036498777707057809,3466348180898822679940456747667,3723878399124258614864468775574,70456386216624325530816945786311742106,32470161148251430589084,30992789678531565876407674893996702,454574999821002989960434336,379620269776376397172642465,3783299521304906568672933286564,26043881735241000870702729293337259,85080896283817780883480220993607144108,51026364518071902160213723459415971862999197783007406882460354,769333011451831871378782981626337270385560595697996507,116241961720,6302379020410373570212165838966978702515700650434785874702,85080896432399606458927044153314349843,2476169046524950453928337249052,11330150730907148002252552587154253280821121829,6302337110022217366125330739779669727595287420357219095394,166172891318783489594643439000368780134,137396319401409276979338437709971074000277029688172,65691292666775102956408944336711229457434086825502108595458939,2436495720376259463439580763004,19959772940113096557003625862894487,23909826915584906826649,297423793991242611088888730,33649779844097590301598,35420667275173707649952,20284846164662158320711406885868451,232516193523393480848098784462217310276285723200584883791431320430146397049851,23909718829193849738237,1361285002775754075700382475666719119348735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 15002624059558837983151581316088542586811918770364366136560819802739054349586567366537525216425618907268802694693507527388408790814897527334711187874069117438363550440730553813072373131229719763327538539651352857030766630405869860791083634383002299302159437293262829686473533062303598343475921666395131774428893656879783776742849878100029693586075486179702166416947611326470665341926512453818645059478841335513164753824300595118300820159126573358946779218651868454803358709212034605298441119004201909579593142593899932798414426809067844940201105649687311873614653810556852626032725117300296672771021867067330454339629246438822541205958458988900245447570839602477821387994818360825119567616141940949439166594976448607685547385572859233009492520768550613433108923040428250353992057165573701726120741327771693903865877352686538637101426134235579176055794475302278019069947090394304482687290851003057307655135197187038733193707923028745571444933054667268934297120680177514840451514859456040917746338309360751661714100004472159953860424850781663915526708178206406611748406594323799322292157234378269571011496270879857750225473692046812121373407494983768881813692120930336604370378678123738406970582718395126275754241704099150810778362476049259146073340579032840245159856170498820943297446875763112342541667788381285831049702207565127955678042368217355728489012548713367199166717580191258312572901363350957808044139576362067606124087208403974818387169066488871604791710036415139978699683753210703484668497745117867523196819621162841468766549253620376619604024389106243883319453784177608363308935800449607996721137655585116293513943159338634720707642670971849473160606683114385882317961431912911724591865726303472440336905366555712444724127435250260415978579228585900832645157050448513229852303609459351171596940285160753698124440820301066361315515538895903968684751769734907987451191801232680629132022041922264494998905032896696726399335880855234111771439784753384740477580812783583635088001804804784860394168809765613153540154289109694125543084918964012999273401165033110790846738609871125206125046296436349351575569584609942474159377726349945050722231615890886576295828860119010146377708117060216311368315933979380906834413640604751853057393990083883091697186198228766638743027532079240788157317828799471596868776345272732907096070597819590806725558511624666478677081283890438594982594268353113316394683234083896245012873550627419783685866677487905230226303521555108555241728060959602580683808292774463821644884179416353273883671667756845666822305494755407927139399026682864574734375564100329926008542914678972146775787111870122291662520483286243593867531075629082219814673367847119352236868058697868698817186935379509057439677933091854605103684631126468913165785238044759942585613612855570011160210053937031311137349035737490777788740612372012885243806096302782300806391917864345510176958371014013893778405755135132675105227234155841883064742821375691335083135415963066914646371431565082119146355271775593118948441414716971949813354582674313809940206469005586940832671930266497935484614487324180109368452010189970734451074809568646873203872001235328422521273552545443997294068569965975201482678656071462650984057590662572323328601492270)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [166172485690399667443894345174160053248,696981373615926245292694270235690526577665,20284846158615905638880020959695876,383168100815253521239532163320635263188547134939370501,33059484033738884518965,257528946796050265823351866,1361288325845743537990507529104133618471995,23041728536384761322409794609124412,4540129834176255038,23909772878986988360767,32321614270791040504897,3783299521305050712447506158658,696981373615698460698393135481845781009477,37191986873674107360327,25962752021863695313034906650055875,24339961183164980600127593654916292,696970071039894946381681397786508253992133,37191554706249824998823,3793203037191682791817545258410,3773395996563116707419159270827,3763492480676610709047746139564,301058836672403184003356077,32026394321216353146287,25962752021863695313034906650318256,37486702611429177890226,470287197922664710911759796,15701080457594198021227052535199691893801751999,459410703171527897864082881,51628745605305293131256465472692981446999439738112799379723753,295012731564574974148908523,25962752021863695313052498836493804,680637185043761743939122031412482794526189,2416724952245188739340851320303,252571493743627527547370546258772760049,270826834600862953365214706,5709671416650001142840272022768066078206072307,2466254643221563339705142220276,28558900523671824005096054224492021,282920816586794545225930230,2515764992124333273787344885239,2515764992124405331381382813176,2515783127635229215284381619705,2377133843235266624495679706618,308312538371269263399065083,278084522940468074709784060,2218658173032152630233998300669,2387030109256473972392024348158,2466258271770738309985568298495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10294927861625911198062283456025045807289162532185274415930737090094124645949004478135417542167114676029039047296748748759072241172799965711625707721327814825970160783832150304895547476651405981230873244459156572770318694542097047418645627703174816259082250948794941817951123452602882695231706615812084979306334780128165552926874907717743487794801725709115526352020231736114703124474310117112528709814982196691285615601328965962128094134450923175017969044868813346004713907526594545915904743379665356365075710157834713390712067984658371241664634559880602867310692290516056482997724368705434736343786758992259826600756245424935855106454255600674777949810944183156490714485704695877286141468588775948764516761317360081738816900094896029697058423063280755733260702032858688432956622734220755874767437131137298471135623426067143288818200657557618437754051624825618502371460538396512150595428855822639392786715913549247904561209589877884270936347258355110852670113250674474761973602266030997522962108139652924337772252940164544149862159749152024476815860021444133510676483447923777849135846551392122098345130728309650470208397248747924784360887347219967359849995695465703192117799960544986246034753405582157902688950642062887075003791437742426248857005635198182729370507525798717440432949219588173091036286457538421194589523774100622343291427615546294081432852365486429300975746729433526251811186538371458559277305702229774041269161673028704451399554096306828110210190653578745568213558659807379400070100009453236012657828747378393246501156068368153998446041086681417260428637985197980270902499246219141818086520828204511300371959866596835322739479734381912395335070913679850242985792318888127103674787136300981122835389595243714704005703780654673807360701512850850089091716068493368352932808242242966064970635825701157596312682179037080993811902955829430145329170493569998827780384020108824907145021840055694597601599320614316340969749043308314045986517545464293627566771765250252088706954669195177201686921453003478846650062550859700293864092532603699185358322326013147249743612808881268854607649066199566151451589425283797146962477676642801508837072194624545037195565020860604990924120052171823027188045782176072693897461694584630520265412429396697465781593556610892225598495097057208788579345478987373660828411777369590786234058867946465477733653807269257514143474904463576777385817502217379985437804216949445816474122003291506809274831369122366883519101170957465766041550720133930740123960397200081616188710983129770115632391700474943669146252967459501797169417953581066855802716283283328201619168018471408277456706426917486698326808721423113617769606778374625507622508543410638067096648342571969182551624210495881345172247855410036035325561370663503899223328476967918325268756517316463786462593117073034042105334734700937986407099061972286049247321484007512531725009654655988774057209899997202336557173926292091222397828531604179445632590094192880180641472874548265)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2515764992124405432539136923136,2218641246004390487587191789057,2278072040624234737382498506242,2466254643222374020623417742852,3763492480381408751883483223558,32174472690159777060360,30108185147923100734985,32173968282603196323338,27451601799733551109643,34535655966782998517260,33945143970446965806605,34535439789602838222350,34535655962384952006159,29517817271173190391312,31583672463447323907601,30107896891158669956626,31436639013189729228307,406215605132538870822868500,360275537912893099765470741,340930363831959589640279574,442483380261475680100226583,336094070185619924984600088,355439244482730615270086169,423142632894712303955416602,423138205676134613663028763,20203726411630140624105970412557853,308303831273901293110203934,253902021312832249476519455,297422908529495076428682784,151133585431458815287268897,19554540751508868847439789883135533,297423793973223807016080943,1257898213499540007081870235184,1257898213499503969488221247025,3763491271455481050856539723314,3723878398533908730530352502323,3109856503562975099229216085556,2476177509596668168808595822133,35049271596843900279592537636476470,454574852247050402700891704,10385831787687244639828752843970111,493256788495342665231177280,493257378863210619048629825,4209143638755366494641562392131,115168220740,113023030853,104430671430,104432899655,105504937544,475123491568991181428037194,107653666379,484794307758040261008234061,484794898125908214825686607,489619974782594029768021585,489630601404366731524511315,109798987348,282920816586794549789333077,282920816586794547641849430,282920816586794543883753047,282920816586794551936816728,282920816586794546031236697,282920816586794546568107610,282920816586801150348760667,2317687329479129066854140876380,2515777080644479513137025128030,2317687329479345239639475885663,2317694585100622522853365126752,2377127796244516922344565118561,2495970040015913428738102269538,30255578934535570724451,34682797512225863112292,4863953572553266791,4863988756925355626,25680894517037350786669,24795270626727871911536,32470161148247404025458,20284796639806441709928712057919094,423138205676125801732085367,1198451700629332496592531134075,4169536812676645655879899420284,19797969280834683930549271726265985,757359657325255166775555532412909103585025021994866311,2476175089826333362107297896072,1723415658132555312354313901712,24795342688717003560600,166173459780896683451945461498086233753,295012731618624756815861468,3733738388515125134891374221094,2099749430075310915933848213288,2047259028161239386993897260312392239421268,30506962616218127946426125511300955,25962752096817538851023880478267229,2416735833167861145145346496351,2525695107773648276458404779933,6253324199153043715372595002687889431158948277703473895327,1388516236492877648876440582040058982569888,30587141479196564826027067517474722,2416739461273719756116578146211,3464761277863167428397925452497078546352203624125135624471301699049404,4576066273292425150,2387034944959824488510545729472,162184964378319165392880931968048699332,2317670402008789161868189243333,20447046011897116604632826269276103,308312981777792936201656264,17201147286443001141712603029739465,120308764873573872831425423744676304844,169491417949436385764500845661399553999,30831778316589461103425851427264466,270825064199759061132023764,232516414500611148694454694622707633002118080338374650843655019923867490490348,120308764873590797792900028553122191344,282920816460693756464863217,3464771154707111906176809329908812891794348365692220779789101600511987,2387034944959824488506250762229,37192960029468036306935,422945898561475120609545609981789682309763807616974869380818278399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 27176472643524305827686576393468849682495407458952987649249068627490314470576803029864909644863997587058275072694872098404376240976937251855503109380677271349599053737408415402385987546134706026625061870579068342139155169248898590687261713953923377277587753572350647610005780899018594022405144602263087108076032894884144645195809481528669271254520212689447746765109912547288201033178970564989801776300786519330248805670953686142303409609388893343249731734778002952085950225351218198822005805220076232845799098193791445667199046320818521678906420452191886428859542578265677863486348011328077545328295983611984227460494216671606945243287992266464109500200744515733098645917198278525956729693494985730381431893895002926716381009683694988067123427888879771867168101094921601480714418728090299104633352943407564585273072453397630795170322373764122353895858358551122342384475137023328995720713304745070385859690708157639077094226897824696646168287546540356901922927547248491112449078189347869060735487141227678516397645926882808944166182196607372983505184500468047056962476205497157535940312429696417175227442204836685740049338911040184419591283530278194080656356480325550252431153716856211206748223349347978599998446459200371906405563130162216940123397359372745762006297585178976986985308412161984991920715050164073553479559667181659143983460271166583678048013319664033590035051234767253005816852653276892494750808260363734134716770510929832934636602327975390693086561166479142257126905428940076710228714631413716282466843378932501261335287631997698933566684244672268689978892371458962233337159074487397839242468320990081065592412279950359808268005367598625717550064983148918949468858257074163259742243714802050916593075492246230483003912122681615045434697530254004119814013026179671776182298765227864579865385364228836109894552454491915561427658199485243601530253905542244171203088411907726170002741399876565942458204383394103641743525180692611875241628615929093716508017416752854336722340536232123038112054782360438074434534381037819896950218345057411201007004227010670387078176126999139929793138974566344232051200442749359791999160245959444609297372772244457990973131010539994004306985438798901050915489464424741086299402820703948931408043037799749319965470822404937361857132625061273982004197473995596226322443844338464467659996804820895599211434092213476858082060228605833244902758236471278665365852173662150995631742118012241790131073615758795112974147161078284736910848714088342838939614965052095909605350693530896832828500026970606098520248927089551241022019432488461276650060045406300103542988864947437171084162975723607854023942231804533337005058858031487764027803799175876050751766895314248161794684207294774409636301097530871634479820952773903574907508438692510918716582424459669611868399788130337803028231996145022068887379679353872463231440990959663636107326995539196526406919521448803373612649990138916978733009415568775368003793375649904666885238051323842429918530092340930029116907281929697225462446344911332849910881196708160734464983858575566797651168805080685641794849471539209718886691685988570038743880677348345534243170773018950264952809599234614140183821594766184093080561513492730206353346481654240912089162856698505003009378921866185607540363598695507296777933566548467415370405121094)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27451007124446385707017,155537688445777277236064237862169876491,302267467019816075650635821,1377629194593401295419422526826369738512433,478748793378407555699513403,1881891329073773311748234582077,473915451030958104606414910,5709682305021128525822782831440113041165555781,35569592490168375711815,2525624985795799388758018594890,155536227646776834082517557187716585547,308312391481982578569746509,26714110365535969745127,2337456890013122228009368131820,2436525944407211570107343935725,1125555035717727387621891896995810424908734679542143259,264782796933714012697237789,308303831273901288814614848,167503012097160015910174668602534074689,295012731564508993519982914,696981374102476294813105850433238800832837,411048357058066173695498568,270826835087190140470204746,166173297343346817027320409715485776207,696981374102783355927101626065837685741905,308312391481967185406957906,218840368692951995351570910,257527913490109977001728480,51628721100354108457826136094410016728154878296394162525608420,443691420259010822885677541,10304702164988673919436088834693607,3763492480381300674281539541482,279289906678997778231400940,2218658173474874488003027540461,163513705180270131314024230653755333102,3921925832277013384419533462000,32173968282603196488177,36306615475246240864755,286549955535124646797253109,27451601799733551274486,2287986436843855914930518727159,20447055915424219487700910005819897,2218658173031323945910450526714,166172485690398457189837095243128576507,696982703249649489134464017534816590240252,37045314008291889781246,5397357526731373475494443725714463767805499903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 234909615950652936851218926288873390767133392524341117020531074641929132888512072886842202093002757960799704453609520067747358661599890461740061862606084209114283045276559524196679147489735849075464747669578616354101637198649871713528871633897333686223497305525981726290114930534981029959017028869113400933721782115534631258343203224829465263840663889606892583263628415943554722136618305138332522984610820843231651736799990144939879842452487455349587714262880446211747147362683001939698617036925025766474922666240189547496175627725388447156560001040284249707841816829588536211890851658045634755372883677355297028687098556153663834272196178227137855482072388794315395827410527018380928184854969956935834382685619731153497866931773674368017200767381282677796400801069274890154642892183373986770253001910440960436353961038725731262587343254391099048087279448608343311421475461573374233832455612000289052348156897580529196927101914113110630537282466913726976492900138064584430976215518631484370094542263142386078977939427114147295753787624145339544570291668124445587105758785017206141202984461986770086597724828123499509791858404424610640167651725953274534270235436901925204900497234757422905161406698550412155060725248815964358911154930739851912148706607051645551946593086266889710854996186997906158217490855446788495377649811763853957138931782358141057747685338746419468567799036807409603807954918930784939362408195167321577140804384898606754104636510532489089299386735979851219567441656063370874203176117555266402126494172668406068175044145983688704229378192354584518070777244079885001394524707671909286816559983205368442725420149866740779102291973853250453401341564644446204233791536089682857082672572104029156241329095811360152928505972425182522942067674846692518231946897203385645540880036136102760782107450878801598125459850157977145262528667171716604338891109747186123702665006900060356489808112071143215392350780195260741957434736145663824704081212256321023954304357545486707965653497381657112146111510934649702147856649543346135647446799254831170403978252443978756216465794808587057870002200302809099436203432754471539487693365815870497640814676192355013615792875332955909939693360806693423918220967835198425097579425596011237158305237963752455440558335107882085546255289887672682160777964848196113182997326565011785662684396812708453050577633763662708260329697551266224145809825935626041088461032860822896321762133300369344542072526059682385185299653761453656456488492582970896430704241302722804563130609834805505620017753834931041308008392318140176823222376832762772908505539315610563052884535498881094463468812602079396394455581683932864608832779534624393811972760778033089061434210185934089758112068179985817698784279133885871553728957140725905459282853050797662684544028462505304118216662861771585980684526901300473474287286120020869309231175077406608472241390637047417941103413783547874194321258648763654949626735618936988323009647161879161366240842547068513000813197670542276271984689152068)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297430878405763593101482496,295012731672674566862412289,2416724951802412882353000192514,2337507670653596706381431478788,15172906370813698856760166757702152,36455018197933184129546,1285060426603059688525387742198205064157708,298634195532335740548815374,27451889966313866500624,34831632655242214119954,1252380687980122083773900954272265974061587,2278072040772331140514298731028,2416716488878935716590216944149,2218613433034261641730739706394,224884997160327656261294619,286547741313379242513242653,25962752060549764262578405214034468,3109856503562993133419739552293,28042438110221288938023,1328622551013761494998710371054932016241196,1361289658887129437629985866436478412003888,37192905966481298561586,2218641245414040634032957692467,259947093583189105867266614,2476177510334664067738701994551,1361285005047542411262503788289988756773432,461828554846816746537982522,3109856503120091105275994413629,291386101481408735602809410,301058541308287839143500356,1361292982525234388692270779564035243088455,36602375944750834129482,34093618750726335109708,20852842772501821809555395412171341,207960034568794951560469070,3892234614885201898028365322832,4143813095423580753,2218658173032098587038469855827,168167626213903181131345639724951935574,37634727000958949562972,3423140386208717406,32617194547928806300255,2466267943767591037377671600739,94767127144,222466703393909317098969706,304676020545159103629892204,23204334450932379557535878146890350,696982703330798934589699265315005591984752,3763492480381408725489834433138,3723877189608053051911195859572,85080895838114635599865756829499791991,33059303711606328695417,2386991415807583766335438625403,160191122354921565875793762790256417408,84415795567505076860223833260879026818,295010812923025336249752195,3109856504005751019983640271498,37634781048553328581259,36749337333015270103692,28558900518836120726619945607928461,25962752060549764298615998326020751,369472147036818,1663987281658921707677504772756,2337458098938887726866921724566,3763492480381156539303864474263,2060145022143431281212756728472,305885979526585640750291609,11151712112846314364934975364545932863846324896,270830670784978366701148837,36306507388855183973031,25962742157029450015565003040397992,23041778062448813709110373809429161,2436557382677474330519436204714,342142536692963524563442348,297423794045288006176938670,2476149696628070683185024572080,34979170576848733149874,212694653870081251430629978591428778676,35049241881443712377145271124761272,2079970197102013431823213238970,285334093019179959473773243,218841106670827709916256958,85080490189924980418096507144166087359,269618647533881749098732224,34535601934582855080642,2387036154918913922263687666375,74445774203715786664649797383481400009,2505882017350193135371082406603,36749301299813494135501,257528356446190115056556750,33797732162838648167123,291385954159734693022898900,37488323902894565235414,3723878398533872664338930375384,67797524626382444011397843746247809754,3367337155682124784364033809116,20609315192253432851092488552979166,11107110622449821144963045813918150368458709727,297422908529501671079779040,1990845768713719373350840834785,3179184781248305345582339824355,308312833285020260097530598,270830671523630291931273959,33060384707474399075048,3763492480380742148762907876074,475123491568997776618756852,253908023169185270478725872963636599546,33797822254624552360700,276871759909884328860097277,20284826335851861729320266833140478,227305210955813386277001983,5709682301696517132684382637595283649372756743,37192960029470452226825,290177469963011560450562829,33945143977044304173838,34535439789602838387471,18175247753479394346870346760854288,37488324131594596031254,680645826161727554313344410589044968659735,4594082886394813208,3927605124642085657,51652612997558112590618,37635645810052944599835,2387034943335700362080709516060,2525689065948707416136997935902,37340461887071689808671,1663987280330666062377869646624,37634745028553745963809,19960278086147424687330798748310310,442483380261466868974721831,459410703171512495842433832,308303831273890294772243241,276876482798848542256012074,459410555597559907776633643,264782796915679820830972717,2436495720228649453464509324078,1881896165367509749794790808367,2971186667866548685143282326320,2812711000024906160495431031601,162181069680248262223097674804340464434,2812711000024906160493820418868,1267792054142494204109090364215,10304553583165017636569135665093432,8600633083084024112648552952437561,9087618921352024811390322480585530,19960169089388443691848181800868667,84415876746671973370733302711711669052,166172891338591740477356867314714221374,85080734143368688331677951454622817087,85080734083947566003203784101304638273,83085512698250258351621328679371316034,11463938880508502269018927886364352713759923011,70456386216586847059251190246918003524,763345238440767760225959042232198986003956471279393605,14274186705065594804948363146619334659224279878,1017711554404873293105251045721857102048736365873601351,3179183572322485750752964516680,691534197289090749127813928426111381805898,37339633152170874706765,20528215207575680902292428127738705,226095842306254599969643346,2505877188731220994898714172244,691534197289090745501036469582223857687381,2505820363018980637602563234646,2971255582984216922732543417175,3179184782133857213492353768280,307104351141907755173976923,2080014525801965732132583763304575209904988,304674690433802031716014941,461847149182795861154798431,2268180609716298287802381245280,16552139941676952772131134916270945,37340497948865331534690,253902993706008952314042989545632242532,430393531643407235837729638,19797890041790804217986280237177705,34536502762275232357226,156867889997223168094144632988953221996,296213834703536110908840814,307102431437616368896449393,1328615239042711351138387875717699641547636,168165922333026845865805284418285476726,2525695107773648283055474547575,1399410589795486789484453142734697555499898,37340209683300512242556,1842265156787323341012868406141,285340734711847580704873342,23041778062448813961316353404705663,2436525943521749829174854392704,276871169560024181851691905,305885389230764286928853891,165508034357877941549331317120837098372,295005647258153567937764229,160191284663678515975019082395018632071,19554590263066253201888247389887369,37634727007558166059914,270826097595949486737202060,163513705120849009428325977458597370765,2047287610133040995634280564431437151083408,37488252021223999970198,210377887631196877067918232,37486918810581583502235,23319422911065019685789,163512407106055497606972960848680131486,308312981777786339131890591,291385954105731089848114082,2832519253416520878227651763108,2971186667866800910915966475175,2069076316738061166547399852491743299541928,165508845664166816708965218421824560042,1377587318962081365952726979761356225649584,10304662544861459577661835069660081,213351478877943934578174558548930468792,483584496656866072398339001,276871759909884336914471866,301050276284162521898818491,1388518230497150359338124037827282993126332,2525699947904559663630645042109,3763488853161210035821708483518,305885979634683029877070783,20284846164652564932834603175615426,28558900518836120726630940724337604,1344956105193903735217760836003125836127173,17039707665120274088873382851348301961787218888,3486193907448908450652113345482,224886916450593578097122252,1792746345847420716211414244301,14686178065182070543226130614459343,253902021709162212166835152,422945697718715568723562903095222831733123053787901041747063741414,90623093233934325547045950278082303991832961358830,682521274089962391061284904197256540263048869684714479,307093872184388361979370481,232516745811400679228409871659239171289463637207206649037537472180198761733119]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 43294605978968414596391016313674347946613950733224076539682450440793476024325752464644645247612438464467608283058283758870786964648772690241575111820134504815744466009420215508218623615343415574354184441142811877949305494498640951601503166204381954509932404700420994640783786961544388289291628756249803080786549668025323319961361047009150056518316922800969788107271220754881829621132505149107529263306050883125176416421104338196090548093214848806670976703625156835989379702574965049935850613415054500869419648111008910611908469715999010700090698137133602562253203455136301207466455697578998824098801311104917638410009144619614506751231292748276362076018989566804927928995917742764208283033581939077639919264409997403321056207454715551391171663517677824999602801085128254632218219974741528167915665834230237877188397665163266675723997664899857544514924678378607423766169861204898266647926716056821292997948544023814721254063114396679804611165961469641584323409582689416164505681737850985864463378902330041998504381771084205996622786802008121295126576016500206386323379782053848401211324596868775789640617241107914917145157749085343528909071115349113068987063717133292843951755864561194759722219509161018342861131069232227051435366543038949136787084409423710898451746192140151382634853301610015616269994864781977099765387316177733702624070726692770450217538717298450916878815181202648974408844252201238922361989429714127191443287560153312903555367766240216673911133123497686795673914165519821223148969661067688640190634696619470500680182046509447185992561378653327959456692450950128688724101384403124597187401423831208461285479791490187797295014055546125125336594417804655811579181508344039018943151657523264759153033695523601578962748368171091086184787554519354687424075972115085997639143625246026292311964369771226570570461716123260079498610739167532140638253972863326910248684899401237166093410162591364176413112959750394852202244035868859663770979391153611112398360771344839474555398034716339520917435763497181254964580369900184291863860001946320038957762263215650152127295057953580977107364021964782394289995022218228845273136403916346045152363415618964299791981968767397492713020589014558949624946897011028331933184763284720380731866256095908692682003034720425615485823917295455596496807769189242277360267523607621500900494079942414578362813758975403100236859924678138897838001718700357286209658251552122203702097726389255555764483331115875688455185788043645687442245732320159648337546395611474172230783740955368577564786997877030950762142676845033004478669644398988316722273779985674518716081291170793089193759022165140992752295321899647781767059429429275522932965634507996481922554207616922351483060968183294261494660060619386821314110986862939442227945966931571203648933567119865367228856011660494752674696966146413557202152533334364044172422113988629145458090188453439737217366362740482518553814912204378087273250368236688322899441457241484911514091482041712020545687045040676388971321055918284070866730365231146227673904042055639232668055677081823473795231962513817139996320335823061014828506033019419520523479278879790622931208694715602876733488328125722681469258894431264569557948998239276036685910827195874252411155154651145073024639986710741061932239804723188832832359832666982671145866820299950967850380154511735137276834768597069397298997229825907283286106869873297796998372352653831721903253696241335692172955947325800303332300665496574137341315055858629112434027752965450260534497346956228676857013529150019163590571261497749130156442287939925760187972029188703654942270084684912264989705819469228627930467852202839220040156502508963112771579069810299618845465446680124508785201204822164028978835539399188380330178188758303309851623446424135448624911443535718693283013082583808781543318464212612922347826637134199698347172663832689416817465875186550694351850795431081579251878)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [299838398426794626219514926,275668145617477685215927358,301049538324314381729176640,3723878398533872686337485446212,914749455099658364286264472475621459631173,3109815400085126236027799641159,3119687488328099291270843735112,34683914569881133915210,33183686005751530602567561067568205,3783299521305122741461758975055,28883300214535330769677722660805712,2198841455831238706829390715986,270822702007711306288634963,3109849250008075445639591140436,2080014525801965701904715870424972638723159,1109328481019049873395005070427,1339503611224640976504080513083081382501469,20528175646692177059173232735951966,2436495720228649482054496197727,284124281611710407660215393,1350402613011954167763103355039852359064677,914746799889189085788320324952079732972646,3971514751468765812298149403751,4040839403409636916887861599337,3971514761209655621493510642794,4011128842466787790290282617963,3892286598695391283899966692460,3931900670211633643501377428589,32129000735384866431295449568910446,31885611839484597423848291916749935,914749458669699214114196137807873013062768,111664239264854285348731183386030513265,3892286598695391290495157410930,914749459643373729428114477731924622384243,8337278631144080628224158321598397676839615586908135103604,75530207811355952999785152493060537860115417718559742342929529,7493731023891333137299940461641261956857011322,84415795379334564111387180996718664827,165508845783010271029999256279255358595,7493741914255329007830958923515170754182454406,56377825827973983313031,249913038346299138246847887142071049353,3723877189607782855722345995402,290168910709783553533025527,295005647258153567938288888,218841106670827722264288506,3367337155829698736953710189820,168167463429681738999859479047105158401,6302379018583496550772456827816192183435131731534318312708,308312980876996044913450247,28558900526089675608296524681813258,5082226417237648656227418010226850905108510525105283200798622539259159,5709682301696517112872505862614483629014392089,3179183572322215534766731336987,50222601286723538082250399494152719508873725698807319785381151,33059159596418252840225,1822468994720084232015351913764,4040782583748739252703300099366,1017734208349350511941552503373588402169571861363629367,2921741598154763339183692062008,1388477019642038132338975296759261390183737,3763492480381300654490329718074,2337507670653596743769121791291,31436566948994058132798,165508034338052760244997070594711493952,696959437215908855178366088571340316089667,696981372966780199252088483218218273381701,37635645818847963880774,257527913670236370182446409,167502930630754756902391708598337936715,169496691425466654134731393572418100556,1034583358044182896129036898903944974310733,914749459156645421378929708885013779389775,156867727846897155285295531647311289683,36749301304219057397076,15416453767772203485967539201744216,301050276284162521898294626,297422908529473087269969251,31436548934595548847461,5136146305147798348777055972497133026348520606052032981835149148888430,85080734143368687593267697174912048498,86236893438087927687913492638763161068845397187956,30992789678531565876379096182627702,745385576194847825272360970181831409308952672137321847,11106990803175119096727528537494828058008984957,404843138498626542016066339639785727837417820001171293999212010889,127827189898764602977485812639992082181953664024893132094711048080310343000246290928803242,279288873571240062810693035,1845485298955040657158925203529046324414053298997731171397150426808293857005149621,1904773561637985284470034278243599490605364544101694190987756208338797300905057750,38633397597270677051610503794560391218351115801131845386058892503446491355696444124148047411679702953169536327167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 138871501436783390126238383725749337842785296937834448130758669062054351358036263261774312630955110766693747195533152545997303194907099191257059512810073727776373487071632562476776269205114203479228474882491622663045460078563195833595417240221173664770038225338842152836788511899521379379626959314660508447930960454922494757973364042723078122320212395821998258980222502432922012518172816491340523046234307447706124876462969812993512499873545863279265171074541854886400873719644877703868815299230809421537631972671114640698572816007191515021199378617960142830822164252050399947256653456283267102712070540472992390544978288769381136057894565870039523274268797651656737287500553333290596144768241678926262126515295564875278983095682151297574894524846579701775747202699510299323723594469758873259692302789359682630929514127675872408182341360969337725320393400394872834455530197137857208918078571500190256422428552188179480843224297664746045023680968399555918384473094099260228258038924687872838133351478202795226301651238080303149896504512096676117512949056370233860483950931589674106495286133336883051837663997682866555472287727476315966047490476053202664151627184887579963422012945956108744148552878792559192887290286730676369238072963982449488267384493568678073741582480750054993180546413368109372032056267333243624316589396463729076882254388271397972422843895505000221745339493688997085932237219735262772421260987152147106793882268818311120527536541764871751632505576861828849326570400078625350968273070908882343011007180114397693958069174536994512008813274720271854490726646900082817911615619693091630641829546168255048135445413981507925055216827971584370318893807322359331376141759792387026660246241291474609998016720625724785546990057745219064190744922154864483946307710941438249705060321892184410170402262938943660061878397689966618172426853276690162172077473076243924911242249709964927731299953729977696718532431284605743169585007659503381866963643754431452437618237163429865329470859851668608756538066012874239753891255831419744224467693064458502456773330691382701707527612394662342672039421990379801004645925593651202192272165235740945824501055573387849323270831853744631490442678816221638315650849876559852759210763745265654889175479293346977506133643746480429153290682306207135316557442356640149064117189899403820020263032953393864003367617995639419698172842695595541041725234318967951245170298165572902889109348269510580172043582823232505056363296590256891969205566171114838816294791102970431016096963033485964578803510837638352725759504466808098620108163625608812410447734068748395613030752229061185539572289992776696266204986498802714577639427380706423922315830622259142459385230335352689016310385921683463897927831855496899418221126744691017140136289942782417088790527509186811236562863031384033226454580760764283664341823219478039500053540432869889645475434894446545100317889478442859020895655718815440007592291296903059240555088595593171088548259262171710859264103355278926177887542546891593853931609875599467363570238055297749277761503788828041716308113653670491751366251351581556350431483258939630718938855993836956404835972417203153765192581904)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6228816243121226863909629223116287410403103902066188361293,36306489370047082700403,2069085621009909248112654954242737271905919,4107749086650343041,51628672045519331568591267595349066513212442626308539755175635,1663990909469398235086463442708,11107083394542581475485917338986481749727649654,33945143970446965907322,36306507388855989280686,301050128710209930880229295,51628990840521388327041031399260508750546119104914857573392349,696982703574168036743981425088602657791967,252573441607734288093055238079165407202,2047307549526969234807441359943370072661987,160191122354913103394281832454032728036,51629113440164657598149700067022680775280808604044632261566438,3783299521305122723869572931560,5149968556888162834735050337365605376572607944381432158986396024905712,22716853391916786698027702912458737,51628672045519331568591267595349066513213624064623579298177010,224885883342633533208535028,287123632921345231827787419304745279478,75532341398383558544465243396387877185148765489279499117010939,51227280849372871670075778418566603550322608525997668092354559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 683327516730873802717329858453255261206566822400191184882391920674888687180756836717331150153632557246254714395105558446001022090836539474781531705051418212847460621890937654850816587916054330940666442177490785904547119385861363768535552162192863737536095049316486746587269921139361774859726903937933619759757551619638507632833359524637435044302989546460574706251908547915626438286794177346819733761305784143410937403172273045847666647796434239340763424961322619013988254471145087385473643162533969836963987522126234645750253801272319262501748747534626369013475490503736899576278516741218391518103538266938285490982993810524681378009122719002218613839427483877951568321945890479539271969959781763445176339184979278894472682650430380534772279342455595345904354543176514004953526711190820315491108878980162536871876310537479869617214553061984867766293174554645551737081208702909272236153313239685805734239128771900453554645188152140516652647271692351660127080838173319077103651660329995582053804780874355895371310792418988025373241945073470202018067971339642970521766469289120228318259695560362736053340572992974559121240205982154451496202174635938418009797390446281340668986737229855913761450475235896591610480848174032219838770370912336788737157310301484010136615215850766030777372913027812243283339663572565931459244549784891362217754295679243303799296350600759961811395342729581206853890011011462296148901541619196650975946305126467535317067204732988069636583767612166745523354337865374115390587668563283194582679896796927949731813386497734832205556872402905521082833074240562549228353217451261525949501213034786658526002540360460817438810450843275555492403590196057568329053959248278248303831664557862114270142083445765236392590057849896885554225798219210435283342555491359965126358861548533678962134896841238137773687034163957650175608645880102821511592256452055861869172881723755689942396867214014955309389505984504593391749701860306382467070028263974438556060279872309783209819718554515555966993591158761707135463087421528501936433929854362905610524677898981470159624013733241871614298483811972212456461683049984596304164039284479583314917872848129887532706278057093107220653326314104434565255658139955728256991716762491874489116376367396986056601711039903609426610278930673978674819428766720850339371664557785544346669109609871362228656727424641635869828699172001601152415098062789960791867961804614322186654494211896041454486166740632616297115381670877000078903074193717247130466038733427271929574580039607660772210630450492257953557150532299383070151142070338987373221016303764036840848681128950612290828960043176506413071680003615637920047809148433754596581663936251115171330721010785786728356154330927094138322660380890805985171274477036776860960852074130471137627184874772110173082751462525832055935605967283974615651437606760619513107784401983636269301928)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696981373615767788967370575634326090686497,257528356446190115055902758,302259054529800367040471079,17039081617351970857725680492471241819757158440,297423793973223808626892841,10304702164988673883398495185707052,72450228210301701258760147431847206959,33748837860482896358188916876279030563435303153070324069638195,502896873064084296795560364007159652676395892986552383,6302328130556559029369051220135384095851128250277240414310,9220256516530134106009404528116701811239278726931943792744,164179212059802700133947472185606283369,307100217017585012958994538,2109697680940103650995024863341,31436512846421143691374,6302379014198144210462203909525759327991922034829293428848,6302379020410373597436085475570798224330485506104233992305,6302379016025868685443376720959743726181636447136436363378,6302379018218121141439731098265270975256060976620335177843,51628377791409708730078872851618296597003649006284174196121716,37339525052583531094133,34831578539479455080566,259946208121448173377921143,285340291827831633759871096,20203617472906831084594368697606265,425564321925098646422986874,1257880076069948437562737533051,162184477422205975480760238734799282300,1881891329073755308344841183357,10385802025136883935279261779665022,10304672454427731124352693495111807,10385831759876785952599403114963072,1399406600569848070265815528556756437573761,30994017786378045936772819428778114,20203696703488673520364641367892099,35049241881443711800614141754646660,253908023169185266345754480522927448197,124235132778921410630245824107710448027714759893126,620388966947955158230216916217244431118289853142334849927579115655,2466261898843615275038140539017,2466237717670549623838492696716,295005499630151183516180621,2684057110611970326403060211854,2545513032424336043826134098065,270825063713431874027036855,20852783340498275064686309718925497,4468072241212072318,301058835699517911549026691,2476177510334555939558418129284,33060384707480843723141,16876708004474027545061297603486086,28558900523671824005096063351300487,264781763735840319162917258,20447046011898444968406301624443303,422942884865916493705037435122145723457553314067991367937285857754,422945697007493946938019633555807320492107727923230487824747635198,3464772798805475743228705950621524834127465971454075662252873610076671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 247890301796587365119626622670830169635505696771816526033562996781316486569416647088335440393688472624422230606559452564209212995611815324202541064319606669790477881711490785495452989575859044960603368160207474909457968213169048513996815785999408604865891580831449933687109311698379723928205439962639153142251583563468598827712388708007783330523532059308174354539805892717470680088493302142703101942547037617590201007820791688931236668933434881488911407723432355181705454312571246899135988481619911768491477269362881746137284501482072399824135300765264856285307700776844844026890396380578279430072533554488418579535286003835264035255374605780601462222186414432966539920680764566888097735179693193096171873189589756811958742721358304435455798732436802245205002992036573589698253720917789146931516728383495034377281901959231695884822939479008146030030249957212600890465489212757988062655968410275935601487965463852437161453713417076840220749818389593657622967812170931666638052192356676951493145205585560623971718984200830354998155431042321505842626630370078450480038547321214023778570005365715974693750615295366708150418287788913256983537663234461265418660085335576974978968542272573669817852080496670240687098600555711421718184970840156093792558647807148667137376022237037716415754116987542199804734882023792972909661177562555227111705469097630154631970376514466610510863159775584206015061658785308314860696814791638257425314735703992750599523476553684308208144180765236272693513509718435155998671610280324109318941066379419825401796954912908859161002168114352220421203835658280361004742825821327242422079957861602222819163211959225475141802153670418474881863928809296030875767004336619082603312676330424519845879259089811822783340887071129125913599373893174480949545236777564527309462838984191706364358346890721039668550499105360677904696756906390788753783956504333365595311598823837369729067009619890142628073442844175251107358344322742160124085378922840013650355476556286714540577099515120035756546121325117692550700233615284560874982898956263560937485902042146160675244077406038027073852429475932701445880985088919065578928992260816288926582928836673775341423919653267925445393198904116633156036992436950112707876043938919181964788488754977264370879476556908465681736102967676359852297617109002591254188911854453119989914674402986168381203525677471601351284324619975610332845847378293356218666308944953507593721859366433307434981544252637692781789908703052961806252522090871328223943720417533599130326303015371643811676053417990042168721694910594187080044447514734017256997991899401545294183976678420336691254173929083367252542031179904295491699875899457141491063569846592461008743679254740804505478867412179308217455498451283275885523599741663319273515761084805609775173664278167480254014953962884792055684345285702153590482594349308410348462889465128739765564693738932015582598484337493249074458283104275668377917504417489054001071566253735210453668693827832451702667954216614481526479077987881733918812080202155059857636933451194220981425072118991651549025383153665192)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [19554233678300153738653375117042180,696981374102704114470388257062384223166983,155536227834967902260213001824129786377,33060384707474399076934,3109852884902137712962876285540,6302379014198724029837365705727439256667010892228448920167,6302379014197564342085051399626516318740559889568103309958,769322778442371272234348570598194710982342205076578964,286547594045645037872882325,20852783346543937684947298684773014,276871759909884330202276504,304684285605361614123311769,301050276284162518137217693,11107110618461406951252109894178871945481953950,1312281021790073966051390261117092745192099,259947093583189105867465380,251482546468226288100483750,166173459780896683451999504693614682814,2831174512575444728111670617858427404548511500336810891330687064761290564260995830,276870726603950640061489925,276870726603950640061489970,232516635302551308161371880129051715341815367763401787154169438988267884028729,70455412472758985807693058785398694764,30911660040108546434440618560201582,212686865177167964631703054570679608175,2069085621009077348776968584234575009325937,760343313363881096424473206559223180212209678911021946,422942282264149896583684079657789972446842364980938754714613228475,422942282264149897679899581421475372547030458964121304446230504380,2416686261896018120989047169981,28383216561632435429446274976035472833655957847404541955649476899992675303,16876708009309730823519814302213097,15603927260782073194012865002759327928505735473195774761347946468638888964644786152432,15992027000448405331163553733888675645740989862591814168584802769378280828066227869541528775288118758016672684825551854256913394833171455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38769889854525396011625248852997325809403728511796576926620397017007523705271946359128743909479606142114813156627607461778748749243208702393867019775187324825654362537199620393229981629273068316067619878393074617256306495612465551256880787638285086635260511481244121063791567558401134789161715204102105649031915849494174939092994696758044353597877873995447597337266761070252313789780134476609699648832402234992545193166888262871824185548196973893106107188850883755658759200036683946083640219734343933507828098542947343086446910043621637982882986987316453125144056548575642403653765002676388905940637198415902734446157517581244419379137474574334123210987767720634264661878131516185235760445395942249385296031712751854209419115327680020396412994054339309115643505956501549613684523254743440187454405662053333689597462783307815001062001315742513062690137903355132222323623240348433805732347898292440321118598224005727441527651655083157245805158785435114199543257753369227571745076905586338149073079410867068539225077562513004571007277042139182558567197599491664876999574270307634879010633788680266955230606996315578899548528917311461637328734143770866742257542505610495547115088041099243180745290950182954922854977395289450606530308054125766527109890681834309433116281739629253811336285042365966445836796728238704515591940947183802701175333916912378805838276608431211772624675609213203229363651492828468431171988643594491723607179764421935008486606776176855730632999645181568075724606150996049964036217426349173816783999261526146970298201857473298997908681239086342165427354822364966192387290030945176370263688959213934425384547674463248946898772296659223346619443199166626796523663931898452301266183257486177453063151808669779065943080139798754534887346620267795956755041748105259940210622599062586099306438417395520948663680127380127403909305179818135271105131452681736502645523303197564600074747521383309053563442875178475995595843414538515671973547975772868590146589116339425649179026045547536772253492832697453467385312156131862165041991129226437463836662121826350802880143557808010560093146574726943522086236439892717757307986113048814272094548458046374050477119338084463068899480770516986042665007678135929649599965551099261328824961712122959754672989871958009776514186404725614333683779284019669592460849045236030086456293581149588083470318134583845252553408510735495126913236064585789579048869277930141210582377821037276300575127219711362223360968465798387885749140952540799070649564380923181442401869146831022783522906883250507906985648754951486541943053579097380794853938904177406642404554467777937495177553856578562193476250196646922043398708291128595052411672563075837159207151164539519421806589138193750320565616146344688792457022285563925298261960256814083550975659563894544282163717516129837215260119208891565426354160510743131985673780755872206675496131960705595252579075358385222667771319196372921089832338405430816532870804441081)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [90989450219106941139921713006793126234778898801791,229721881895267356502238338,15165857116344564392513795631502671420148294792,301049538378357577257624713,299847252377682207286142110,2476109802076023393826263344287,2525695110135119783458046682294,24339961226687048228242968230929591,301050276302181319259104442,2386991415660262021921964729540,165507384894864844945265952432606913872,183777976041308259002787153,10883765568480735694065833509699131316957881685,6302292200999905462140459690154455013581695421519869420887,155536227834967902260068886636053931352,20527650699663621501317155126519129,23041778061239888141703923252995420,92815345869614391653378076971971055471406689297760,6302367041576151327328345069303042945036728258932083959142,81851585525012918960394948820043018404479347107212,50825497277511151460848181134002292940592131033839797309547941,10884048717309465993393266681098314049619895719,37280545293807743991194158161875326473143025816273163527787295456072692022196808539205514575551251861820181521844,8578333424367464461412896589995654022414458900352585019741806649652429466163942930834993636615679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11208133485486170996102838043772997786496663641416818600976268874635414568841672605737362390131686819542791475644152322199288848641386765367118533653761154689430796930268590868581355522237666657930820123516449691440383703100762600424367631223064539869984583052540321120390929429331695144013460835633286165166260012267053204570701019657046719104829511099036191161032646203697433530038352321317448047230575228555742505297936938701920859499656665325540304863900403111476414895136301562496689198337193745355151433637916975187315027550064888371952020485041723407263105976374192940246662347947131095552625676248764766064949353678331359375076667653471625019456630936285005286626927725882967925068935907871855731278277643212967023524055721579574458856724869483535124969680141415993417098446523400197025722989024168388178914581963151558157070747807651825792402252193309136556077687277565978266384955841364815705205786214260835537386887910308862029324696818482100446798961426498244171225380835151660104050645573597413899720486118013715081210125024152788541957481747974497121177169390971586613829728988068633235144428917250862848902495753676994295617360929494241633957046048940478379807734192382589048488584363459230456365161349112865630720362320633250046053637899230360260777663007122935894841984983548774916403436263106339910679196175384304839435843474476302417649516359458387265782857084678048483037587572714193109274056934908453354839655978935601908316471537120156165521210941580344368362516072571078310839517254278082262261034603493672599323026384415397076283577881024921398452052794202388469065706164738103920679648736342441372768034809519859567335997617110196839289295798990280430358407109072084492814313271745776605844304237137116225712602485506769781229138483851500783824032645750243091229043789683420220888577560262969803628550769845330687062932192999569182847300733064425565084888985990209629916676890692084804000205920514946808431451373749180353727331021438743623231192288803325692478950167594343180306107574122038020002804859108883230023861547842778723521442040190671697083796762962828839344635135811572044304856266542052760002024292176637317419211296998124573093533897164579623424898785998454817264706276048860956275246933534657441887176961427305036409179873959916085069038434523446245198070218551738698468923398713955505813720491250724265434011315200064609737995876839797711501918509430461723364031635394942230245759627561223740597216480447801277869769605452261141193621809547377236351743972643909869118285274242021644456960527674147240636011451412024474567238718790667959750367150307024559063291669140227459318142723887322846932865994602063697669744113326747622593061505362774337186093623495653074806634047128085371985504226587510958818864906718438422026833859649301981791392061283107110894913352763466988582011775723977975593305278)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [222469359995293901565765198,2436545286334863663238428173943,769322778442371272233942833270805577467031311895930494,232514647329971055716446368540548550062978487298985298619410270401848979400320,15603719709787537375228866743425542967188777802604143119511442222771296505599114520196,37339579102378276300422,23041778053986332737620790573934215,23041778053987071111786897221494408,2416744297419774144186211935881,2139382854588404916955612620426,618743462390627966974150782576576597837231607112241242645133993612,252573928345834637301749856926650246797,304682957223349409549297297,84416119897888222538150001747999336086,20528274684314352480884928457844376,1132576038193868484915195230697409452713627,301049243176385011509765789,1904778086091606415717505342356330556191349691645907335161639183407892110167156391,20852803126980523401078909984089770,297423793991242609478182571,2525699947904433569438148830892,1361292982525135343816984098966796717663919,696981373615817341632513648589788972852912,2822658050523853139839573468852,425574947808184233476794043,114733454310287781233566183637665365503833002550973,203122855550841327644321472,31731822944967077963502,379619974628471217819821812,388082455365773622042765119,6302385000508270849463404524178867947797793012759642679120,51629137924163754798804209862073375413248072703812437873174514,3437807905781323917209392278713617472971632481515253462147339509835774,169495880198410778964158449929446991871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6650948345172364064953140123168760505763727424183789218379702395887704862967895772769709506561204313986518793148592163739173890337133038252603329330843929098270031657941978398174902467778014322509420961098128236296488062098151681691291486041126588836325536314344953294715364930944659689364163083385062004926288776921305988199434128513717935896959229660339070116751727380470648604012108379144344472555173269590426071562083830542738042725921493703147334920023362302280672426815241411635898744993036733524312901732293652526533496578268117452505730944483703006930217106020010559871724919989682790742477256775634630912887670622457650509278581751819380413751377697715305354138650075295941559738807665005171239454321640915790482279312806176678400610169653666281606144416844456654842284823990723299144063773308325023874447183500377227865388640859739207646599948541762032946918653003798819567538877931037350396628177381433586985797532579748783112891753191846792643849452126314111032113586546691878732176691413931578893890027728158728227901195629865263137384257802607465567703649046334376902678323077747531303238960599563015249124807061183933653550942252661185310951537242737008691852075025570824960351618517390940969160825995795960076585881400080295813217511395564688938236110613186680967660303639446307211524920148464816670850709520437418965939048589488987252272258691909063067226288984877258234653190009063690487368043990640992329882654732474326948734735611705173883995598705174148478133039236833621398331615683923683517386095326289015074038871738550923380450781775350312786437264599684285873433386613010979110623265344621512578147954616059782152418314574312866649673467875041520050740945876782640003108781299156262448624882005754219164595595416207687078947691237458455477651560431267960221892205632042611168662627900864706787626898793885830178037740736708674040962996906182523237382239460689045445715003632395091109119328125601106300789534501475386417405014743405181960716166894697945324982498584553584072080769743367484022671341634638949420026931741006268808457822325832783378297880774771528578187738085150999792899522901720088582890139538288298412080178917018943601896306537597179625558191625439059781020102463123050964226367588882184250835375367932451974514586137290888131380344302289103474995109353420180481376631348399382170554153839919623613853271841939432220038210963334747199550658713313018558203445717522695239999996669931051129035740825606992300203401280676563715982807050959685137031331868926145322634914733820403197421020164525118476330554105461664904458854451140104634663176346772412307417722456215937532319248171374624268931814617691720173094024977462032250538643084272237498363348522647951571880520756943717576483905593768506148419836565416973050600261687717149122958806656314014010165212479413012590369834977685660747715225362125369138899685606417621966750131438479303928224666352120934208770693861649276927194752151462448059364790655865884730072623670218460512)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [169491742517507646205815209297888684070,85080734143383199721626390246577940543,696981374021465533701562055925855207336123,1355848463680686174829059066782514700101913,20528175646692177869944318481148186,769334106507357281428638247580428216283910278803794203,422945898291699028156278707543412827470615531281950347957006936471,20447125209835894902472200525097416,422945898291699028157304569047793208189806556769687853078391204339,31140950614475461437940,163512407106055497607063043837954632182,10973240797101630572086985925557503430237104631,2525699947904613733223043639800,93912854939854745394214607381340850430565120485883,51227182748719688830251531585538194871132353347135391673887231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 407247175655434606132523208256337150347100713207392435723545622072211908217262866227067738928600934821207273951101588912099728971850017729201930747967813054326816173475673719368439820232062533496385228156183189918440302590797050767248463726549495472134641057633717764210235940315043192490044464607559595654270982582878439676869494084589944296069926079025591415213073399766463161092400751444797153837900226260158880688215437053485093599393002757409113796717093329725865331125206928676915277153126826659300911091660124961273362585345335524993117210277873116092922364831060104088769643066678997792150275106328091146133107437380070880448565348367479064727656626222965854326591546356091954135832753675937652731048932288391004178139821220790753057359304990706864240988747147249432791528529843292937125017362634589556755348102054549816027227664874049934483978161233930618605658469342722614953751672644006226225395968090147921068739555322499683767781384593775542622609790933936624171716612764211036027963559719080077364210161024317306753251749094174448989124580553422050608678404996476523087462175884870657005766775874683642230175878926850659688004889934006656523530745281455336496972286935808430053390040920196740275419940778776148865902823594810794455718370188261600268923932661914145501687673749243445663682980827076604240830043873263702259952033782240404215505256439949893980255080199480111214214465408081575938686741540386140800964948909652271072414724283233629421391898499677302763152263189050669280481092370619937572181694483067516547802177759054281062844751181222202789817359314050990321038237422817855484789740276043006857215091663987427675493679146551437808998283977110051106951075423773325147042638729114400766167853276720405982672198947734671162942274208469597343416468659636211382205186002588946256865176713364230179162757438593295693210739099884608126732744375703476150512281090666929760766901780869269109211469558433483943186820257707313362845162220583052797375539956796573186443446657577495712176236885691370674284513096120006919800877875343458033405336847931059050139538869615300748543795902210765533360823797158970256318007320240614920143104459387987057133324065839165837470218362964990531817847425641435721146689591025867265125836407135571187732485672657817960847241039004583479584041250409685478328090315027364539750157917559371663899289051550592308980277473542147606319609175961422376773991790358974731122599457850847911794122427029261946369454253743263770071428366463441895611591714682568004009737917992971783734136301559543196496614345374459772658325521929833358715365117985699739890447028422381055223237001718394491155178588568506141332095208955612716339610209447323797554487685788505981449458262976756297111531403232295897171085719204181104027185522012940888681387164631228422450710554184306609492669779274047950717586946721489413301231314808)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51629137975060916522983240666920511165846178956346540333902417,2476177509301538271429878000211,252571494337839955330280902384207964823,680631867726080869210926761216704152119960,51629137975064204901667235198486469456719790593140766182124225,51629137975059089601335086641211510276733847057275247406262978,23285474029140240721545706242747078,9318075785337579123797209337041784424810804668256063072971,19960278077684647973476277436033740,160190554298874467044697256030022937294,279289906697023172663290576,3723878399419406447471489755857,3464762926782958638907723951439551553611042493787921871995364158221017,3109856503562993133414639053531,25962752096817538851017276697520860,20527650699663621501332550705228509,696981373615817339209939120385329359104735,305892915628477941418535648,168832158963307725215979931079147793122,85080734143383199721572292067951684323,379621450331966111025310440,93912810332915841398596389485480979141727333133034,696982703574049205384822085774369082190577,3109858921119466405711731141362,85080734083956028926662957472991423219,37634745028553745443572,46773449806549502104435078530350984275945426692853,61388778450205602554492563067688520138807860734710,212686865177167964631703080961911335671,252563705030938630862013134181615643384,769322778442371272233942833270805577467002724593609465,2080058390325826637983610346104371633105658,277154422952923298767151708064971565821,32026394321216353250046,2842427609877344791826313259775,276870726603950612681075456,228514579497274761444338433,218840368746951182229187330,304677644146914148392282883,30107896884559181425412,275659882268902548737272581,34535439787401395219206,19148337890964675408824519141632775,218840368747017152926853896,291386101679556090804841225,291377246269623190708038410,284125167019403718386002699,286543313752488363490028300,305886127100516207978359565,228513103523555086987176718,228512218079786772370565903,228512218079839548928699152,228511775303885807812881169,211587256605230342436301586,6302379020410373597436085475521266109155134282702976363283,276868808088519353312750356,19148446842987497201778520170441496,484804046810152076696496923,20446461620781659045786754267491102,2268127411224274621349735181087,34535601934582582520608,18174831745172671958243089472301857,18580549281233080221712012444707618,2505813108578330964297600215843,15091905485417618053719544393116452,111663751843220015171663143612746705701,168167463429681738260134215456570747686,20203132144795973572818182992046887,19797483953931865983953867141032744,165507384894864844945265943636241460010,10973240797101630572086985925539460442811181868,249914985576535871669682933160793090861,275668146175924032565717807,20852832871399801743476239965891376,11463802731668926757755840691489135146078317368,19797454239743702809986264134232890,3109777922941762106782305299259,295009336624980509334481726,25962752094399687247816815367072575,13630888574881387629948059094625090,13630789516704225927292148277979971,111663752279013595069138603671012059972,479968344648700631291538245,484804047927159147990362951,493266528736527943417998152,484804047999225539195054921,489639751277684055893879626,475132641442308505797405515,3921997160081160453030136785740,13630829135621776633729820454431565,1125487801601826444265025146202155021728800568138541903,111665456209411159274407334344532437841,111664239264854285348659116995899566930,1904750941136173995999617522390813350486911352856951064377770121046483644722359123,939912169566206111239636746503237462278110449259850580,34535439787402737396565,51629137924163754977226510321897263745021602373257807115758484,210377886208024209373014945,51629137924171428083846283101136269551996787566751340695563250,3464772801215882869483587075355642236101962828278720947988085659839487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5965369094988410359016288617421579174415126888247025024904305090787744078082779604180363567432681039572394989898368779794649521155518409280452084998004038083888319752750157623794877166748248828480953684421621992153336637783803126482181503113963973737559814527193821089431014290931650619117001361994588745052700162658505446044624213728535422277690358841313234873584760306643648820381106843503447835491537676539664954680837553377501860448063977128850311980116513729627842214570055850284907404837908165305026797565936321027090576649058015265849256710624100949219369827401730701270520990695363238742934562145679262954727338170790490619092007824061722683716507258435428635670108456680654533270598246590170035327484457603775287775436913278734085855966339591370199954835805318657051508676601466688486532361418834384428236422142713013087860187806799773275817103147452619755007958699760613116863067738582259465720473501871337490543673972289533690634699832164276335086528337594142017503926934623695787761856345698294334206231924334966536564815440006718227268868326374207890659944439001162113393268748225393802183549153154499726698326028606909905451618445587247154287243780777668863308670303954441053184533390287799528570906803382965796426510423360763774873061142927911672049464409978298878971941980355108887527505136181098871747944928647340301680897265795974425890252754526554427869614948409323327424649928274393847865985377008103928574207695339139771951331716947707743630582020936018791983658621663866218089277618522807530847509906960392776110889593692605649053903785040409053672829909382595349767559599769484040378864398539966323913124718907219155484023979921917804086505861145274004631000055504494524528653104882170478215514302056627251930631514799267382418451624908299287353886991233721433416164158867310260085812342911843387001320578098206563807490427650094989602595947181445535016834356443774620252234695592715436505739996649765419439620546666530515035428240436406477250007913899128604116972752047828906706996661355212023929741107539922523168575205780858442100668053659286488440977386012202756428325385500481792153131102071104417782142523292867594912109178522251011458495895156193698922648130675647203597326716871408116013344330842556989289858726230876279968243790767336998547997028182913508796606345616950385313888345979137586980685228676271878958468450312466672215729905726277165533553681643041733738912916945684055655136524168389852970285026006967146264571617634946747799954927447997997961363709763999698879779254984490983880991079298485201244055943920755273647185787070363783577886294790779613001457247526124646521949073466856881897876943578005444326978341875407550410721563427168090852755895928185602386932823284000050273533197359609771264452914163975996487148066705770971819770915625806920015753461170219357625347340041626432502302087768196043732010838917559404415265960403116898046879069750634559003219129322671075416910795550550191131511216382910667567315027313865207726591620650721210702548271348690403481224876222031769380137748179056787703448807347537005251491720992665629812350026387849868005710587031251145759817172278589816878435174115471641345335476481500589343858449227359184593338161579124)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [152215023827184312238058231641702214663,769322778442393051635708543552089093314591210563612070,696982702843813119293798148591810379394471,51026364518063863544118776672821003315164979351222615653920173,3109777922941762106782305398190,162184314865784846490311425783475121586,502896873064062501439570159561996315501581271747702217,111664239264854285791435048746782830027,3109834742898240070094595468749,10385792149422749001145461331373522,111664239245047244425017193807754833364,295012731564574978445979093,4576211425201860056,11240936858418666293953748052032969633069510106,2436557382677474330521583988187,33059411797997385592284,1742414548765372492122361965492033324854753,769331915147197880372840123778914833734589109144661484,19554560545250427179378010209136109,270824178864266266725854703,3783299521305050683868794793456,165508439570259505296769340490772655608,19797771156020980372297468034067962,92084594931168883884629672190006414558924360658427,11240621053117752693453729103852628852461547004,168280369395302462784586722413490493101273697623585932913862562488424166600191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 38803218764778959083846412672891335460890111125980921124002127649480185635901280460379701092913430915981254871177098707013689838284317489258874074632323579170854869122931882185358112877743040947800619295354924577476181812046257520224965487711066234391982011733709934505609922564304980671182201874903736237885293947030782702420522426709068937739163358637046458008241787859023735147446268002025329298513025513381255188242216844989259968685884626194530809876222161467708838878777371571018445839522289903471983661312763979267976429761899614838319429783528197126885988597155183889496781314174516544228237178924087571845866858767684105405279276118674262408418035945516516494359908441504525834235672870700385887305686365560206786913458335090377882466130461166268414612089398129108083511118252596049153421478480645542875905140238320514366180281706351364869831965378087203241670406597237080898151452727344810950424929205627290203536110290747973985020842366686240002941508559724632327908894855326136391531776310326192931070078547808258255645153281864569039962391931936837738711063222397863977912294855555992834274300808071284402585538900105258205582647554564177042175697090948338331913966611560985380884555515312110975265506945732759317543678679088564106407023281921908065005204742541704839736785729978956250565775998514371526602580881963741572830923577374871250359440468896012325897289643620483604573178321162028518434721111472768611092367061001248859431043193705974670664680134910772682222785581255952416668729521589386015493285629048269227316511623995154609474616919948969762065252141454514433112193828648637618494714682417371620106184671897816760025130493883688762514712608865556726240411827738653669597508478421855653357558780958300669731828363253563501328106727761044438629337234770081222851613872323594149121011798375526839217482702247881293421989588119632142426209457426951238232426973917030545958239671319879828903042939563413283303632807586753492773157789820846439752499582333008579569096758778514509932891806874532189608093852537804521572853260274601231527746972542609303389498023825846965316104156104997794549176303784017286457429345445812340267077444471389849242331448694591921653128792187959123160919151615826769280874782076475085876379791457299985832892693142334472814658484383976617035175873568719286504786923485118082926872299597911906673792435700123456727556801499412118149511483908805214367057862259184003350239193878584628885985798719060636385140002106878581465206970098616264113638821965808631357661597889574778701457619781037595268110983813220890304245508419815966780318843464964934525607368239350723756772619056019974391962717026399416684235222364504506094540008279015806416064703083294164347982265679752794170296357891779107748794036546674119030000432919536371982624087396504661349861551474469230660515544423721477512967613066426225173643381376032215285376101790033004)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [19797889998264751588655474400472627,36749175161640532422197,85080734083975371739830841334800854622,36749337333016076430946,37487819466751489388131,2387027691404276312182170594916,379611415068972046080716391,3486192698523052831414101716584,20203538195173783657722684865162857,7493741923562439789122951066445182179172363882,1339506933239945138193621799231560516808299,16950276013910804280271629165074366377573133935,85080409377202842645930999019253575280,13381971624003563297959823989270695592199368309,10304662521891426229021343541243512,13630888582135385269493603172101758,19554560545250427179406597511458431,85080896194686101006411829217623584386,327643691449323746483252867,33945864616756353707658,203120789515474282090868379,276870726603950640061492893,36454369571818324635297,769331183504082619622801770875240251360043910015397712,7493660246488566155870118368387782092279197523,34536232493505190309716,218840368746979769531510615,212686865177129276496447943445840834394,2080055731869835063316160683557780145876829,43204940484966876809023267388385046368,213351479175094277213506707967919959905,232513542619161864746047060838722288194393650401817518231936982440595338211194,301058098604442265301823356,5709682305021128614982271691762444252172267389,7699760493086360479608657839559567537224261957062285406079,301056475002731203686313857,297428516934256602317959043,3464721778320771480527108184555571153145166164493717351223833071103880,696982703574227463913447700413956364218250,253228319048638126180440218127293558671,295013469470373315278417815,10750244246118282175332814375716670334011977632,162185370066125327062785783724791574436,36749301304219056877477,301056917940763953852592039,20528155833606477321803831685951400,167502930650565424603708655051845578665,1792740300775546742100983033771,301056475002632243613282224,19797483953931865983914284722433971,270832296386511996796022708,291386101679666075253616566,28558900526093807769041019041918903,85080734143383199721572292067683250105,297423793991242603572080570,142243623358560248810873879190975033275,257525994920620128942174141,27009258270715322576831,187013026192155857931340382155074981692616754187261946332875963260600035369999935633928132,2466202654098657617398119804869,20203548128916948229182234786279367,152214456147500003997309205588208791508,85080734083962072817891212690069270488,285340734747882974793609177,6302367041576151327328345637299643536163426259746721542107,2268133457181772466007695437792,16876945707096785960011804034150369,25962128094038380723412692422668258,25680714168521618993124,160186253972428196825429833474640064487,3763492480381408793662777602025,257527913490109977001734122,1372167394162077348693837990037183735312368,1219687656266128356013880578235401487003633,310731571484824760218824690,18661797760680613730648160872968180,14318434246641341913014760254647186483590377461,373645862011154436988335225410380533430194259129367515372790102957649375735807]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8368979276009093982800744290300212993569676985422774675076691995928198055425427967171022769687282950971152004418871989310987726439458492798211850706419689336490114566821595555922326121744249932599378876790997536399110610291108319927646917747589698369161696578250412844206630713992029745468952777530824825920159189491331293082748660637360327085862921919974894018242062383534081784356672434392118782029633577504367788111776174769663100223700103473389070897490105472347220579788021811205010527023389972142399988627545274882487802837179619526116581901148033134490693380869192728613341500012957216957665898926134377574020678675499673717312294398932206388443075199558868316242280847271280028316965658550199584325588977553159844878939240652827113190404103359238401138649339252430424284852371307852307187027183693061467646282090064761175442297589261427808031106154811517257901180092569263805015454604988811306406846853923349888916882348419766602724265431914714952579578814746486710614159970839076640843067043444852084222736057628798736132881915363032194496419641432596005597500707269400350869937557355363064102575247567976863031371778944814201862149647615139725981070484046392124241229560467075455321645859813090436434542019938272861001206061711204282179036741257472453758412804635834982427188270211099897334107798009142083476276308863395334959897916657773706694109610555267687494845680665675640395060508208882943503877176308289425408696182363168689841822625296021591955783775497932812917275479333123152209870278436235550093571899367512746188764331576457426218274412415666730856317318426464016665617735791772376681580560182697513198117656207152124442305240288397322387057586443597477328442929223549098847546345226560184833625829664269341964831973833848775614631490619111753482428671113334374121285634892826659537263270473766200849527174978207586618148121838493029959244114722083988017853839853640218379958039964928172552614081487305444882247338350552365733042288840407377272850001712702749573445397082856404970018480448743831078343565088373386092262925364769353330034527396077210420487268296204984750718826628699211653877844274103998759513536388650092091044523652952939730962954944400995732070360153296980902713375950680870569047170734123901393766366166008441432261014398114886152448838037175797121379325910956149927900739832380053322510657054842108613570344140416203474788213952073448178463130853974979330792323283517601525339607791297768282576078590322761539779294616933081545780753768438140586740443640810872683326603638683805136805009586885343031193601139999796852552028936426453751845957947892497586082279427889418532676766640468219423203230691924403127050314417235919074569736049596848524578834901149913615948852857071356353384769052142970266434791039484538927039994580169452074525253563690586488377524819827553382694522068841934638593245442306462631732675352948076409652162655360137566934931481243417411932728103795882158842855128420617998940047196373095121914139040013803975670109376775285314047421553411746419298655850276604952568676540878779670560226997938636213134260293291478604435175332255534271103348095482193135694994435744749829581221844699492083130036666608722610761821870874923807659122837577779397045256)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [132938216032259358608152706859912146969,1792740300332662745948470128666,5709682305021128614982271691726413256130048027,11240822502272811912427750652201928967499034652,310728323560831094655037469,310728324137291846958460958,310729209581007385016938527,310729210085410543282434080,19311191453972049745193017638400033,286549216710475402314002466,214005698540157809305333795,301056917940662783750451236,308311358410152487914057765,301056917976691580769415206,308311358338094893876129831,769333375756538615977179076398856054225092651193905192,310731571556882354256752681,310731276336919580865998890,288967363623833793138536491,301056917436259625484955692,310729209004546632713515053,310731571484824760218824751,310731571556882354256752688,1399406601624681979284800206644410372599857,6302385002336575192824388301582893355550320301128247324723,6302385005624953876818919867541184229161957095354095546421,163513867845643277961123558786656907318,310731571484824760218824759,18986494609136768790096069317111864,310731571556882354256752697,301056917670446806108221502,958346813383256302786228775756497836847167,769334106507357281428638178244905683926083221880483957,379620269830417386161746048,10385831787682522525606837301981318,3855733148426889748600529785955812992821346576734909733548566222811278,132938216032259360084288597902396502162,1257805267187630472009568809126294709350549,33832327020620519869034866661994646,769331914254901285074260872714023337942064196483985604,165507060326789955953965911194905522411,6302367043404455670689994028701561395801026672559299408140,2278040604716272238664222847245,81853547903477443977509067310401100442682784657828,914780033997013858675504494119135317307866,6302367043404455670686670796324061999215788204534809932268,188758245818256041771140290495912751597,3464762926380856248085550018575842009201652606488310100327401337926131,422944692793911721002176448715662712224289221071211251102353633791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4931851412694604424848351858170307813572054529969107317524272087021515170889201109150641975971674742819818340644074516143810196575067637989402245542050037093310594771129944157639204577612256705538948777148580555286154626483195313573013069394786383887914470975736708948898879585253313132250377564623536960639507475178427991865866125282875119916381055175120307453653762251171936097075668352826910185069499458111105143656595028593766843207306650126296974750770984792533607990927437649228743919794447049332857395123322338304929463107859981067721203982687363566730753041131881030307803951091809667136726139003251174742185947521830936722889625369605595497248831441930173441548814795019141694798567120269742518888444578480556496281410657044587787742311021686440999702962962383983673706700417979921038921743474909749064137657664959756819979851754365297921104133886976914292661401546089138292098119936943951562127116622934443877786906035514802182284756116626949069070791469859476636669423091181311113606152582161772553800980131294292964077914092978675432330928643844056785729337289800316763509726586074237124283103601880089609567617819608890058989232439166124002789295349376924601829018895740520178845823761544777884866990610407115926105702612487290267498050150221226698029157112984091585693449845460326358013690442064205714689744274015484534569125513578404698773699259934083192350499022643917316181695225464279275784771417446541887265363164633470773352822383216623816534329015845421923233824583009107344648663703141052316330820511529859643542143346182296278232121735558506825774192604613645470369928855155221083688883209521704761033701793727480169694224604008076994411095571239897504465488371322830990328675622573692453426391131929900659498575475631974102393427579028940101465311441898654531260116272610457561882085443985809532281000937001626901314870781643587386487884658901073671253041235443697455435200170169818710247776749845185245815159482787592382720121633432976213373466755386104751506835492433061374453957790389134084156154036004977952913905747181451064415388686254764939771735530606089985184328523498181682571874259172479299686709730178950659647940101080895378258960262312811774241788033005198806003730012474630797556974940423147779638617870833288625201400991518260008985763837321988436452819840125025550124012817085414917117452037656243022889047067971264191000836328098987607937223640533461927611294241302454785652359462274416590381248167491496243029345980571330435147551436911517850944235939732371843331422871121416181223965647021246078091431837510863369037386296690709179420645906267181231558652737209841916742082035043132479181379122804567015755403269268304413329797660243513761451433103413427686585378726228177051565247778063369203052217330537068860971925928957943427495935475183859802402461508268834860995450439871782267271896720250853127264145762222009415928900627087196958520104433667199405379624621946929771297262668061917436522937164116684576464581707522767886173639851423949736274246141870333649317422444403422009568004729867437)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93912587189319004525666610438723551994880883340221,218840368692951995351577534,163511271291118902777154615176695395263,2416723743319369188481472017344,6302385003067326011489839760684735771908461810956213597121,9724284714493036785756232909914400537783317452,51629137924170697333027618979067551527969933748520403101201384,93181881091937967144991670541478123220227838260207,15603949493767611330378386781372847141536023249665447121557395708715397779769808303103]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1578948451303071541181962018059939814157748982302100755878523183239143313243684421668058323288316692725631831982088379412688796299209051875904751555134101578790498242191176784289048589875143906821008521341092246309665096332642592536159553857904875365147956682449897484575916268202321521072352729989363938743408748231103918964189022686742530772387302915154951361700558531296671956762556283299854200964737566666613498191051856493603292828863391018060325060686700013142127774847451663983792455531464433536084910280394413067073830571215638613473791565569575688907868824119603766143646091916673671418572405956453505480240037544020075418772281629805538539605191489660122503681309082209757950533988356674536769370592504529138536270055330989052755887318722976724303985036619778447284777666217888268654422241049225914083087399454527208104900097678879637139526686927238049834580099718562807236588120712413335426840882097255314820384788149587217701812339773604261334436730843813119660414793556759980537819644038178608824528029266398530917513268793977281625593314238609685163586979601358663217288364354282771579025649630450699964044841277468160435798942440054455173095995532021364164980519318237376708495191229819158398447465450095891047252712092576618790300948530346115666018075069801166623082551823620863531530084046205859286550865919067691538251927683059063983096669240885788757381436562791211699516968741572802059945187149399579615105770541962463021034360628255075984753412909304913486651747001774327281755100647324586190604683270608485083148618001536356072842750658052014100824729800526052112306453966190459011908950191101548144250175508693072821412484832400543211592177908951886619712031312435721774737209809861599220409275003447997684390754175734893648781871338019465116602941752613423494225168222965306784448347136210880731929782239616996296980986275161127251512799056024907796764474283498083196632427298363026734699908547596779895725282235366369764766705477979096531166872913893970352436463464340830538303149201743638547404032731857109282155034646887029152944807573428617192852751167372431608992952636067682539745611622730942873356854984414364661350518520694228811401083911828695636673075696921918004996559420215500380679913751829142255279906558924736641295254428825214182818879514499780892499754002736753863955004719227620632179197672212034907947680412871245560711846385872272004017891473063160669628817814696162243519685035433279995270209952887538886926816732419692988872614177138417553056323126827110190719504309586878806132442254628439817235638192251507128011857187573244192927836658662560663871937509949665605641717055447452926865339974674137310119713026743596438872624960225051611489279144873550200033972089656346556611048666051688192888100731767792456025948657204432592510062993003090144201326020100015153)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769322778442393051635708543548457888637169632747107556,769322778442371272233942803507044962543023133008245991,696982703330798934585419044165379387536618,336095398351193232072324331,30911659965154702896478035964245228,1350345450690151244911968732504129016870128,7493747369409538985392363754530598204315284750,93911471977828524442619971132412512831023031956806,6302292200999905462140459446448611396732673965120184825191,20527620985475163089363524799182187,33502422112677936674157,2476177507677936498795610748270,6302376021042211088395874512712905908491962545290001429871,769322778442371272233942833270805577466993925547636093,769322778442371272233942833270805577466993925547668991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 18696650266136654203469787704514350487748704183090588604111655995034295674942093630373620877491742313291593941120343732224230909531471049312318137156472071401165309359932631899864283450813577349614664033023123722815058162017980741817040048394715456187103271908469958604272716823470838010982814271628693493261954665000712984477462866243059310274082648747594921360899435384232250278190973575238636311655583943967426716590791094178534730106751344296008273977733257607736926366085092724620732654641973270118299470928992951342537321900101066386965819149148310910234699971938494975005413258159419725480887466787257228699782295275748158423669283471881957821325184225765662893833029979855996972238465642440661038292607700035266352285423659198267034658299523141305533270786425724895204303932770757432422914452528102140393196242885722445493904398130002266279956805346940061571766671523995387938186125849641316071399552617531897860933803839243526986115851706237327587205063722264802596768667388318175357639022475953180800837636985190281308507654304942888570088729423332732212296835920323589706090910596650221581277352206084935542041044195028696333826206585734696140929376373816610390837034794062506318407257913640508704099508264209397032483764714391493103838933567498027704739381651724941631127147633015112093798188043972065634802957378016465682357202048144984875987628599698290354192080731456243579036900064753478734646787872343988099190824652026763153710570580476426768001351502408617866218522896211048674334474157156904115535861963012744291390459283725173423934547545960482036489077671085206414683592967925456323590951005672991021231893855227307433035244663227641140946502658649917446584922566819521468245739357817739129890484117581750705536282974336635229949818387627941336927813261491664061556666644389483136229069061549609214702887480090667287736765290801628987798861701374125810253535689364980323121381702365206182605616792605923532922566880890355944017646126335204073481379154245463170930144331956537248372341152331111303996650975415421502585823743056225547262499950671211533152143583622762127352185327021511538560613109140776456585265234303340066097846312935264045790522329441233884451772123407548338681437388074665731977012718163532546351189237026106532828755049303283558394061343236827164164770859313094645970682120261441715483068548427571652962665665854901852566792322642781115051214159667934590218479174201342618793203690295048838856069001972880858119638666509304946753149423436979066955094750054676149002579417340402554884574333426759718805661431850937780998955729752518308286002996209344352831086159829725071786220491086172633974698537788527842876931536755247489915514789393361766643385318214237527178645912021355346618037826762135971505459629334498002879271117808250893937122393581938001898297115208)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769322778442371272233942803525185785849093662390007722,3464721778320697914750085053572956507716265023722217750702065563121581,769322778442371272233942803521560337402504209945769981,93911471977828524442619971133297956546561090435071]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 82685156359380093877772872998127841285597207003388730974398842113860936603624446896592948239980454773787904986880635115768229165990733279603870372085306078024886582287529420822205053826463264909813667006009018108318878630840333195192014503839390821279724618235577783187045665885983216514309136976265315043326446679051878099636725873266555030871230679952787099807866007999653902066229649316673428827865664019710055869823423027059343056771989714190155030540104892801325064918262475952988346634828884602829133072253324891446451474713871132140038906038140045285457279699204265470115878382975417896851126110110943946977167314669605460653098513428220906356301173737781750993436441250595093683575527221840304972269643607823729848501953137954271848631934499922559106535316078184371940192028046746200903635381104175544223566077054839622075788946670984099751019660408684592596780203497438518589327214164489681206305120814676534565175260857343898155719098587038281667194972062148717844698201646970375184902096736931517361796309368619889837826882048423269356489984868443585064078731929571165231253181191354809636508650257785599620525929208029968596884047483536488610870069626870441967109201307140021633266737562918118233867172235317058660216414002433665279253436658067143220216027378570296945159792983810073493539201190915437808854511911143478477203716595087750589825066582206186797826343687993645796802958812809417754971893891616875229819236934615897942072115831318107481391552287751864761524815906005044695555957997235638839540067787769787998886215022768693093807724756125016647514802266144847448650583379449687295181713710771937244887720235312548832572612946461672603941277343333633096957810163952695375899611978148759633578552724044657612272900538232936027048355605096542665794857311189860756915018728296141803960462317469550287219533464853620588130214065806324562293269173374587856153781013382970261383401948110955504113852512987011362128394807704857225379897766565897987507314155416910651580650725634467984955262810848024639368822333193124689898188505800102280760874014024056789493605564287983146472667103733069410939310595856633129257672600855987778336958906809614604184642405750869967054733785002987655064521261824955647361587512289077444153501498953409961941317221208467992730400597627656830217866079663981523820835940876597038350917839889860119521563857253084538067865789805822694606917718957783097779097520763929553855275408173956135587807711680193123087930546891974190895833343984473200099270714711171490152917535419760418121764896515049330033108776778432247830513487359321581358313141379575099698776760045965375814574043903892738956412318158621357544640018532342565975103927884209154458836006500397359542360095925822181173579285161903160976802004129018266543802529687790738930046494403329310015259287963908430918362900632494029307506945607428748986593289748728666903216877215604214998516907393991362841693758592764248440842220816796686756926965)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11463802731668521050124508194730355771313141766]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 7 s20 14336 (Replay.Compact.unpack 7 14336 312299745771947599352445657040287939516040382)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520585036877073933455023306583225348021672026073006763671552 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14342
  rw [show get s21 14342 = 231584178501592337520585036877073933455023306583225348021672026073006763671552 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520585036877073933455023306583225348021672026073006763671552 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=168 ∨ i=181 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520585036877073933455023306583225348021672026073006763671552 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520585036877073933455023306583225348021672026073006763671552 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520585036877073933455023306583225348021672026073006763671552 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=168 ∨ i.val=181 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
