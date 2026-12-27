import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29138736029715)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 117108257235091)) (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832446984211) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 118208171548823))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48930482233367)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 32437673615379)))))) (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888236565)) (.fork (leaf 18143888236557) (leaf 51129237069845))) (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076303)) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677861009)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 21442960056323) (leaf 23642117529603))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417767637123) (leaf 1351717)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 125905424130211)) (.fork (leaf 125905424130181) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 56628540153895) (leaf 30239724199971)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89464347826477860678582308)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 101716168335497) (leaf 128105521160359))) (.fork (.fork (leaf 101716168319113) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563)))))) (.fork (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 1417261))))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 24741897609229)) (.fork (leaf 59926403964941) (leaf 33538393350181))) (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510351)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015105872015)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 106114751783081)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 1466419) (leaf 63225610018867)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 66524279136281))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 33539064504365)) (.fork (leaf 33539064504349) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 1564735)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 106115691389089)) (.fork (leaf 106115288670369) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)))))) (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 123709085556937)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605361344659) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909905995)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767885))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 51132995575837) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715324264476)))))) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 130307497681093) (leaf 130307766132901))) (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 56631493189671) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 139104396091627))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 139104396091597) (.fork (leaf 139104127590605) (leaf 8855504637150434525356)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 70926084186217) (.fork (leaf 70926084153425) (leaf 70926084153393)))))) (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 140204310421735) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 2056315) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926621089889))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3490053)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3326217) (.fork (leaf 3211535) (leaf 3244303)))))) (.fork (.fork (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3440913))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (leaf 3277077)))) (.fork (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3490073) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3375389)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3457321) (.fork (leaf 3375405) (leaf 3391789)))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3195205)))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3391821))) (.fork (.fork (leaf 3440973) (leaf 3342675)) (.fork (leaf 3375445) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3359063))) (.fork (.fork (leaf 3178841) (leaf 3342681)) (.fork (leaf 3359067) (.fork (leaf 3195229) (leaf 3244383)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3457383) (.fork (leaf 3244399) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10469212167)))))) (.fork (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301927012) (leaf 17046683655)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10603446283)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 647179) (leaf 1695755)))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 13892714512)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 95667980976156)))))) (.fork (.fork (.fork (.fork (leaf 100066027552796) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 139648446742556)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 139648580960286)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 13893058618)))))) (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 139652204838996)) (.fork (leaf 125359358771296) (.fork (leaf 139653010145376) (leaf 139653278580836)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [8, 26, 42] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [53, 51, 63] (by decide)),⟨(m.upC 55 0 [51, 63, 39] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 1 (by decide))⟩⟩,⟨⟨(m.bitC 37 2 (by decide)),(m.bitC 40 5 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 45 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,9395605509,36243148806,37316890631,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,81369497767953,151738241945618,310099059052563,327692318838806,362876690927639,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,393665164447778,464033908625443,340889143185444,393666775060517,464035519238182,85771840229415,94568470122536,367281180872745,376077273894954,393671070552107,27651248172,19596021805,27651706926,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,195732667797565,230917039886398,160547220000831,178140479787072,230921334984769,195732665831490,230917037920323,459649822396484,477242008440901,477244156055624,512428528144457,459649820430410,512430675628107,477242006474828,24430153805,398961164933269543421546575,58794086480,63089053777,55033827410,63089512531,63086891092,34536232497912903700566,178141555494999,204530908565592,169343313154137,239718501879898,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,408630210234900743977504884,208931102888053,195736424386678,208930563919991,490440443531384,477245765030009,472846644777082,543218612277371,490439904563324,543216462696573,208932176760958,204533591281791,208931639627904,208931637792897,490441517404290,486042931925123,490440978436228,552013629591685,244119770468486,230925091967111,226525971714184,244119231500425,261711417544842,525629111111819,512434432610444,543222907768973,525628572143758,244120844341391,525630184984720,521231599505553,525629646016658,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26577834143,26576785568,22281818273,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,266113224183987,266113223659700,266113222611125,274909317206198,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,556418657849532,556418657325245,538822176313534,279308438048959,266113761120448,266113760596161,266113759547586,279307900653763,279307900129476,279307899080901,261711418069190,261707123101895,560817778692296,560817241297097,560817240772810,274910926442699,279308974526668,279308974002381,279308972953806,270508584964303,270504289997008,560818852565201,556420268658898,556420268134611,556420267086036,560818314645718,560818313597143,552017925607640,552013630640345,379611858025047785011482843,3723878398533908715133967536349,275657520292919820109484254,33945864616760112255201,374793864665728548109258981,295012731564574974149791975,27451673835331179581674,3367337155829698736959615799531,251482546378130106297258221,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,120960507810063,129756600832272,116561923903761,116561923379474,129757137703187,120959970414868,120959969890581,129756063437078,129756062912791,411265404080408,411265403556121,391706724463775440139620634,391704363136410020340699419,391706724319651455163306268,31289353326164871090461,33650536567599693697310,394124871286943072905269535,33945864629959086248224,191337842970913,200133935993122,186939257491747,472847183614244,481643276636453,468448598135078,481643813507367,481642737668392,226526510551337,235322603573546,222127925072171,508035851194668,516831944216877,503637265715502,2525699939344351588937154498863,101210296625,110874169650,37635807919851809476916,379620269776376397173166390,305892768649057683332469048,111947714873,110337102138,111947911483,102821105980,110876397885,3060334074553449714211733901630,658865096222756303902982649870322852565311,114094936384,3060318349957280364976253833538,29856974723800339790458176694391107,28558900489821163078034899138744644,27599554015103870439750,25475964284228668315065503156441417,473913975381508598435877194,494455678061052546466845004,2535607095586705494856107430221,24339961177120204072243441976840527,24339961177119318538449310005236049,23041778044314926414897535674814803,2535534551182010454857556201812,2416735834053376898483818205525,22068380863841420033864592079065430,2535607095586705494856107430231,295012731600610359648588121,2139382855178826834701491671386,113021456731,82956423516,77103986311135116197896312785989701984,116241895777,1911609144309427916660282003811,102822875492,696982703006230876627884922821027457634664,1911609144309409902263651832170,1911606725867474862646328332653,24989077512599129068293972283920762,2416744296976998214624686018940,251485055297462513474867583,696978715322273208257674721511243397075330,85080409585215455019622469322819801478,5709682305685905030576451060872606052309700999,2535607092487093927558254367115,295010370147117758516138381,85080409585223917500413821525277938062,278084965896596592349352336,302267613945190947773813137,102823137683,84567363989,116242747798,113023685015,110874038680,101210362265,3723878399419406515649801621914,1709784646780773366659653855012440492937628,113021522333,83493360030,478750269027835068952154527,484784271504135513069195681,3723878398533872666537954611618,3819501137640591780,3070237586602510439716137669029,112486027686,101211738535,37783490022612003590570,2535609512110016986025940717997,113022505390,2535609513438380717716632736175,3783299521305122794240196153777,2535534551182010452662828405170,105505984947,67797605706495997883648211980384342455,84567036345,3070244840157428127491185906106,233350873089307347243700668,2535534551181848309879687385533,24015571433298488652639064568369598,24015492190628864552925920927945151,85080896402656397139494066357909393859,105505788356,3723877189608053071708579172806,4169522296563682141103287570888,111948763593,4120019211105230444883934450122,3050424501049752422387882791373,37783526058004213338575,111412810192,25151356591633120091278263918105042,3783299521305122734857978089939,2535534548968130914852006564310,284130628156466261864092119,25475964356764217491936660864537049,25151445801896717317554086385226202,3525797111177821447951515521499,4169529558678970041954773570013,83493556702,9817300338970708342938067867996641,114095002082,102820975076,3080149578991026791500423827941,295012731672674566863458790,3723878399419406515654096589287,2357267556681259363553881133544,1881880445346907620353327534569,101211345387,1733320387077744279796490441197,2535609513438380752900200042991,297430878405763610013012464,2535609513438380695726400180721,10304078169458791172989369094705650,1822452069906183584195434549747,114094805492,302266581756288516842918389,3050406367162458202950262493687,309522645611314291016176120,2535609513438380717717438042617,309522645593277903078920699,555392668548685884668290331002590109766141,3525793483219698919142050632190,130087472843337215052199129643665326130218905833983]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 60762327630989916920459738066238600167484034320806935568905743587488437385763348604340505647259712856255886070858212196963816392669871773305480617948740121996965283875909277636275493461049517600753449725353839591003140226075061209662909362018036320658379649034694938128378356882454337583581290507961878333247835553992915978961971682114901526306103645882151275337587880857473439082682277211009200113936633002532170291203222354046586109166671794285915126277240482861593063201124200564283962809512245419267355133803264482117190392808211464746541040212585975332771414856706149228109280858542438120450873314059957518034497787741478131806183450567057509656731502727045182100233634687437261788336912778120096184395118671971874083937148454209583129108919555753220407958907663833961284543322398188032778415807655078623111028011471874532663151896866750428792019706705476278400289816666874772521423950694473378732171661995582130397471466865891129767960500197389663753120190015089139567333640177822831523027027769746624036281664066135759106671339680518173825922956665781917822386171020154768140718687950800253427737817010378952636348392267466530207813843285255699101878595796786111110908308411798430013691627092210400056101205993168792156030153727675259854508466072042642367741016695509698616226113845897472909661698385902711989840381478474034883458164229870799224326827340201810665013882524017719585462792179834700368062666637957313352151243872325888876695036008289810575584614780627494387588390594727830734975071663630272691711529794186720674858575079377539549390864262693009995289087430983823505985109118293265712192941379189812659150112911985938491738166225994849954907587284549734739179811136005619548775100622798743606981756965850756357189955908463029898881649627173468638933557942038684712286217330137153744991721539432659285434553981187004302525009621168042979456587882960741946532468557725314847864671533149017562545480196770163352955905636765426682603413877815710050550947604413292486133426882686253092975788636888149352093696948766165342083928812940324577884160084069448720979910154908006140415252762026607596153553009317487844399884438944750302277234600400767268027985348419889116544342027679168247368127019990201944676134411574685112156004657816815932876109323487011466381381296807822210119794271600033214372328101540920848592638941329290390142127121010256645354201604386489266348264258276022941117614204376022649678054291454705528408896476065261816711617200565116874697950366559904379824108215922427558012166684965117494942759801165870099981108927906407914220902120621358760146513435476075712032970610627851258821553432392929819590861018185105999460531603388169191408890186160599230297096542749514953217922288036078473112215926202361057363853340482536825513765565244399799866892989164626198332970878257972118930446119570974847512092888592121841596513968334333729033037690051103075114419887720359931554820849619545580858290150648531442452873927842945684182718418959571615029450971574232018061663389047840002157421068795937164713507771338787083090381876057758846028030995394217436664900624487408692115753872930215612865335611768672679848841531879803072781177726868805477594453995844080647669073466838261429790766456218683204541708231554498623992843568205335199606167336928765841509684101814625052051529299352896271559805225929022120479688786041043193303366978569739155659732621555024198854479905786861731890900024857153177931603047664459729550212571531176956532299449686523934982474112326836112478289788524620155851243001804724709931651177117660886586308939226183780312945131497433648082108250406582575659323193204117415758606471272133334018463510789259602529641212093824590069449090370223541763658225531992766142491782173571230052453485096480504139396884286243795921992239001476268620370972098497807224135023672664088516149614661025497952446851638796730012787453183701435958464295870116714809073843717336658789092016027783992962497381894657417989210099385074087143767586976179584854404696077162621885312446415452272433355054103177112037322695719255966502807566811943782958280291518185352103289613375321234448398910141065400153355861797598286138294349285452046146752344008240191886573523941761450675158012929463426289898047664175052730879656796444589238635221570632248513897735252727199641537577022711438830701695851262194728027750558266613304261594403097259641143298)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [16815420743458435572145318164672261282710884869,75729922594317519256485578309858745209281148339661022053995025,24339961175909654795021939850646035,23204007592449161808782309384983061,25475914766626949163754738743677465,101212262938,3654553756333927461526159757851,25151356598886822673028004585443868,3070237586602492414317411734046,24501695551654658545891650421953055,696982703330798953933988280747377105998372,2060165574030118826483498029606,251485055297462513474933287,30551285336651353068073,3723878398533908730519077163563,28558900509164714133691707377095212,2505862680440595813831941984817,99062551090,24989077542822864908519858592584243,70456386216624323759461067773664432695,23041728506159402222755218484400696,111946928697,372358007887384040822149691,2535602259293131199580342620732,115170382397,461828554846790351815905855,3367340786149004507199608328768,3050356800613450082208637424194,59818018515166774244110451217749119558,30992789678531565930422283925426759,3783298311641415349487571767880,23041411585044945912668983036088905,30992789678531565930457468298039885,1938453072505124126963317885601132298506831,30506011840789780536677421177147985,479948568225676996370371155,24989077512599129068293976579412564,479958604479581744309408342,70457359891139638563532955323616924249,16795033614405725789922482620338782,1709726168700643943845543476688374083588704,115168023137,4248716608564269051576838656610,3060294170850303987673679401571,137394981498228242949207683512753455737151463002737,1227269336018985932251069680207406580730224767764337273,3050424501049680358194627777147,696982703006230821012279327862065770959485,24339961175909507221069350174233214,116242682495,3080135061992547499192057729664,5397411943328352264340736648421506170493899394,25475914766627096899847914417197699,25475964356764217491943257934303876,1938453072505124126963317885607733932200584,28558900509164714169720504127623819,84567102093,73112570400034631188710815710216786575,461828407164757958756635284,1257893376615039338133994246809,30506011848043778176258149627237018,3783299521304960605267365434012,757359659109303853740312229122673507596127815446008488,114097164969,2535573239317157325638770266798,3733780710070000138491606799023,115168154288,3729380746179875505,2047375332365407694500056957029573159162546,4129908222390964493305439720116,4129879201086446822857483096758,619653683963613316060689387169146095526964582711464704,3723877189608053071699988222721,101209379586,2535569612687524721683841454852,619653683963613316060202480557834635400559898691801892,2535573237251032055952574288752,82361852627352583994315969187758495194239724771682765415814105,2243309526880039866490676872651761011954664,42188057283817333183128073998518330621189882991597768869500091282432168951,23193396600427622597866004994373030874168120320725424011066681720751711277034574124031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1896624548991179960815173721171498714116647155384842728154119051186122465583170293749897827062713951608457786794216706951106426070565231733622231893042135738425502895171681898267610859404165093152288697164000610584799278296067112723874242988615163769273991487091377735357760298018713623650138153347345499794175897761929844515662981063430289297753536293384759414494402101437339043834907984674732909322764706934998231504362865066768338552672594972640597614380273287425347464820044035985979784336742412138248398185985166254510580037146602269152363278906889989407127744861300951195870286217203733096462042770799611067406614746512678876512697551044469974697702058410651209572033757949446657135032361042913625260960773673132986217952144360751099521110916456499676318381292015272473575428235432710003649973362953730777014892770570307975257968033026798646818396419689676864113145878098547256199134011055851035971091026301636612053612758215855144756605618307653505404156148707223243440940103808902778290995543516519052147069248133874434531457489700510712743527493861195359106695450922577615221462166778235401008516583652707429182631003030677861763294257318593911280890139048132435866809668823406618820591225752878659486343617310850647633180780854863679420008738595497577425860702758534696717631755883225730570305229546665735785443072359145577641181497115663166719335381976315443485929374624311926751352892999603417171693309615059645090360200208945828903698181512059041157764632120901455641336753699241504002682312637038471055256827281009714242478742769634939049027303175291784285385089981572877715356756136295999506938225939776630255787289402312204243177250860920631470044337138169081441482121235625729202972657037023931186315788058721816641751164749849885088300690758913018880298604939210262454911166058589314728057381343707032255797802114068812404914737079627522780436225083529140423243171288459179678032634024808945491697917041616700051438288877357817059461032302961732337032528356780018381582011654501797494693715574168537054983788749535646307134737495241016069416134081333897699131464386782783183382776449352831823685815259204549879346329618997616135664251690059713613404459271280534084412405754952584491603875066467917498662175339346554684360390016843173622541932372330709331596123683482359609274744981914509561865074961130319742756563362083122829856148372227650035508873027627459924773040806995517438315416413628516892683866876920298770376240058103754823748548652078536514759760071036979337160485040133207210321397725169312064929027604478477743831205966859295279069749912858644317795526645472295292244910123279655614556632216104910082937280360817492914054337289191243485444069418428738816105451693422531098004539535019611226420557532231100882130349534102078662069552544476150226759526026830615420507437920986046232065311048992555290140899814150646072792385277729102414924600138641789829442760723720337004702220423812994480931991009049167478450328552413048203858274755423742264724452594345794776863399451795100805384782779549175821218841739601391390060)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723878398533908688737902826754,268405146651490075718423811,25475914766626949163759140548285700,3109858930269051490465220039947,309522350517419321306486030,3070244839271966393151471260945,3080101211478870072072065389842,3060299007143878265344639767828,3060284498263155432327999657239,84566512921,28558900509164714133691705498047773,3783299521305122776637540635936,3783299521305122741453168022817,115169989922,4248750463800889492696113747235,3080135061402197639036995769636,84567299365,3119749143249625618192473396518,379621450313938518376617255,28558900509164714133691707108660520,3733773447659456241663342318889,25475914764209097614608468057953579,23041728506161468258095874416710956,30506011840789780536692826153063725,30506011840789780536677421714019631,375985080566203897487365424,77103986340849304360926141043612718446,3367345621852282965716307154287,124241644672736649911964044204494490398138194072944,93547390093391728258261548714462894479864719906227,28883270503974387380156560709916085,3109780340941191465814249510326,22717170333585490824875045145941431,111947453880,3723985993964926174641589589433,374776154674522877107836347,3109852885197285618142229108156,67798417171261757632956485501488141760,127895220370994013727906730510039206600894300591555,2476177510334501825987165656516,3723878398533818651929728488903,114094020040,110873253321,109799773642,249922448552422044946299815446302037454,29856974723800044570495402229896655,309522645737434884140307920,3000909317625070300434263119313,29856974740725743914863152077510098,5397335743342004957008384139956039195459458515,3723985992931854458917058516436,23041728506159402222755220095014357,3070273863969513885511768937942,356648170878889568489379289,67797605706496000835523644320311875034,309522350535497500080346587,305893801864919384413312477,51428221658716224063435592711798339198067857310167709481604576,34831632655246777521634,3050424501049698372594478257636,2535573237251068064956504905189,111949288934,374784861591768861665695208,3733767407458171298338078070253,374784271350003903954097647,691534197289090745499707799550777822418421,4169535595042845811601608218102,10385851611652834860714722671236604,489630011036498777707058686,28396324297923745834109919679976959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 46140415502897297616471103868536412376418906579940288272227274219677506205323870349923180304164740857128804604903369171415048830333241417506829668794283250118488341808060502327385995363596504148873719252067078913251592846365657774773744695725536339278774108220824310949096351921618423558755348208004245064795727669471136850187422899075904522752009712035680915529490125473495402240133068562593077473635578330313090961810330599629608588072681932582701253403792768652384466594858347551068859683097922029001868076784000712407059306160676771591727749567779628213392503089969170646196747144478862989118420136459550109792879015187625889345317767223575601653136383021870675406697415742819027041617828638382243672900000828426450669126375404424815047628817947501188351321862328233364130664434306455120023547078955209419610390019083810362281416300245812931498864665030384304594233832106797667767184244300473376467628995468482864267921728278727906382922346584273631101565278173194216876448919038280632748990286814385212010471154583638059235147763019933376596651962521601042398451407776073480239202599699225006254278753031622871505384617280715733099721212154627857812374111247229393162054990933427242308288198549070336080379220719630685762381043608973198633541016027474154998673437332713630286202145779097752687785834384819410743171548647047330163268050676770310966117365060375698276200176634492030932541235471665767996491195452334144366006467942622469194134914930669622684652357879406023367997906112799138823920343317988658290652591362623292825792048888751951956648471435606733107153418305300373333329890409327383692178896881083797681096972982650528808375214201123513855407741230812190248654577870111606305981364318388850858340166721161833636186014040757471086413480034438695365555343291771112286773449516831759431772224071654615194830983764283157075764147901405220911142338571148810110167952031110518205582855988175677619599424269403995070341558170810885370204329663119665987817740588643645981754505268334857658043887201915128254285248684751821764904758283908113759079707114531449209683628483425934510796790171261224794989010266847897671990034051587103236970563227551883373108436301278130916404937231466691280902716158425048420623234010529577717960619074739325856575854276329294076633641040179686343632287330914181811095072921745205329640070173196126561497854130618408054320326665041473795385406713642300568580672832234358929007202521671215677885060913967629939640203899597516670094232384606510504995266247827291352020558396333726876677177608322219348449278317200349463796150704518757779407719165584182170557231524886133104159890291861869992200920128106406541905500927584070536926058648585800841991987183002706609362212377550540272968222225452511260908983730182977977918292829245903308814725571749697468394680514268596135474378893397844851683358451835322830956584945077455015204136519967275458844149355019312593828510911922875751616779580709665819795385286266437134572505554568879083959122893223413114885784666478235109549)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305122770042350179841,32470161148251430589955,454574999821002989960435205,29856974723800339718409370964760070,379620269776376397172643335,3783299521304906568672933287432,116241962505,3723878398533872701733869458954,29938104371886057809117016161916433,114096772628,23909826915584906827286,4576057476125529624,29856974733472189105270564448540185,127895220419994674564521869248765150071068923041306,33649779844097590302236,85080409535713575534448343484636206621,26861378024972473800223,23909718829193849738785,499305255254843856231798306,166172485690399667443894345174160053797,34684040540910610683431,33059484033738884519465,2476113429001218344082526770730,32321614270791040505391,256314707179050564649096752,307094610216265481500694067,224887063195659512342091316,307088411101351438756255285,303476393019612087007188534,3109852876342722328979213030968,102822352442,3793203037191682791817545258555,37486702611429177890365,470287197922664710911759935,33060384698677232178753,30507259758095331026126583596062274,1911609144309572045044376442435,1911606726310358863196350617156,2416724951802412891149093475909,374785156793719442012575303,421300193161343472463199243748149022305738256401096112629746144841,421300193161346467445429544100954151206881700244074142549509838410,421300193161394363777980383709815521383503116911912842732991059531,421299991975286958298484215292161490800762655425133194216182552140,421299991975376763921682150661139649162546451700300036072828999245,51428270755452982664522430239217114490103637326977868139763278,51428221646741044442736131763970694920072056834540750316672591,421299991975331857455838511369974252779724193393559680513534760528,421299991583010009127642370724614459062669479926626937087450322513,421300193161346467445608064400741238523389549276168428410839144018,421299991582968099836816667552424651850283504418735978937180395091,421299991975331857455838473255025600738562026281031985925866296916,30108185147923100735065,32173968282603196323418,32174472685761461818971,27451601799733551109724,33945288098829181195869,34535439789602838222430,27451890065298370401887,34535655962384952006240,31584104809011551475297,31584104822205691008610,355432160788891122726409827,340930363327552033328272996,442485446296811935570007653,336094069753274360757032550,336094070185633119124133479,319167042423477278177629800,319167042423459685991585385,355439244338615427194230378,423142632912737698654918251,423142632894712303955416684,423138205676134613663028845,285340291935918021595534958,233350725623694065024931439,309522350535479910311270000,372364058473490014717515377,454574999821002981101966962,379621450313938522672109171,374785746963422407639733876,2971186666981249111185874327157,1198400920284492276967687263862,3070244848864345375677988148855,1257819624170995367112986007160,3723878398533908715125376587385,3723878398533872686328894494330,3723878398533908730530352502395,67796956609947007405797159546214553212,493256788495342665231177341,493257378863210619048629886,4159609109565641063085958895231,493255017607924786206938752,4090253029095270880087980480130,4090296556919147956344774661764,4090301392622498481251604567686,4209138803052015969734732486280,115167762057,115168220810,4248692427096181505826641581708,4129898548622791936488379913870,113023030927,105506576016,475112864947218479671547538,475123491568991181428037268,106577565333,106578548374,106579531415,484794307758040261008234137,484794898125908214825686683,108727867036,489619974782594029768021662,109798790817,109798987426,51428221658715127535794180961058469886805408848773080893789859,51428221658715127535794180961058469886804228257152363482486436,51428221658715127535794180961058469886802162221816108012705445,51428221658715127535794180961058469895268037160028074793146022,51428221658715127535794180961058469886800391190137900275963559,51428221658715127535794180961058469886803342813436825424008872,51428221658715127535794180961058469886803637961342004776834729,51428221658715127535794180961058489709562220643800248227370666,51428221658715127535794180961058469886802457369721287365531307,51428221658715127535794180961058469886800391190195077029205676,421299991828194324773225930432990985332518158843534777709440734893,421299991828194324773225930432991391089648955334056720845858313902,421299991828194327696719848715742587905671548110754674316794042031,421300193161376397171639019425119702454816552180652147299312899760,421299991828194324773225930435650496118326103933317912275455481522,51428221658715127535794180961058469886800391190137900276520627,30255578934535570724532,34682797512225863112373,4863988760683452088,4863953572553266875,4863988756925355710,6277859074216894019626061492790570148490993934866845177537,6277859074216894019622737530355263750396834303588605269700,6277859074216894019626061492770748600752592474918362715847,309522645737428285192541897,454574852247070182097589963,423138205676125801732085452,1267804147680352996499180033742,2505892906980683546669371758287,2505892906980683557664488036048,2505885652097600298778958632657,494465713594297782285440723,3466385661731481587340140287700,421299990822787447265498691577977808598835609254148974609054471896,305893801810869576514279129,51428221646741044442736131763970694933373487477258644119525085,3723878398533530386369204688606,3070237586602510439716138194655,488421084496224636411909856,421299991288681059658104440884328577861008436379153915941704079075,2476148492572930182314990343910,3819512132756707048,2416739461273719756116578146025,421299991828152416578927863228034047264333980342238373614213043946,4090300178973663786233016555243,231612119898493680807662497068841645775434290274201981006297761959194881693420,256319725251937743998359278,3451289532253368635563902519697352548058764122872502821440451956348659,249913038346299138246847887147439757046,3070293205454462146271476520695,28272963854800208119112306991917681030759625885417926994066202877391967993,295011698492852656843921147,1043088257112402748533627766806544160666670909697376272196694498067518352398978089062493492990,696973397598874853089400212283006481110784,664272391165903886098524722651838063974146,3070244848421623515705372251908,696978715322273227600782983254887592302345,89161681022840688581278618384733022614785442125581,63810651965122397204138449283530168081,162184639830051325739460439622682810130,222468326869541567297984276,264782796933714012697237271,308303831273901288814614296,34978161647371867461401,22068053988433240810523809204868891,268409573888093128766494492,94767060765,411048357058066173695498015,373576969906822835255121696,309522645611320888891643682,277153449070441320806481346283101099813,85080409565402373451361176314947868465,2535573237251068093547833759538,2535573237251068093545686013747,77103986340849304360926145442464536372,10304612958346393861710747389564728,84415389364680805606876328701983332154,279811905220486822755186768686405523260,28485213877015359723329,28883300214535773545715035251447618,25232525848965277569521101042521923,3723878398533656513547049146180,277153449228916991009379161167478527814,291384330143556117121472332,24339961177118137820708011818653520,3842681951956134581177951197011,1393956765381442145304821456161420104308565,3763492480381300674281539540824,24989077562165678022353925388539738,291384330143556117121603421,421299991583010010223768598722791647715433104463839201829399730014,392916535835196397548017503,23041728506159402222755218484008800,3921925832277013384419533461346,80427868072397680304756257846635304806,82955900775,3060299007143878265346250643304,277153449228916991009307096971806906220,82955769709,51428221667700440360329908852215911050559538123662045371340656,37783490024808610928498,27451601799733551273843,10304672454427731070294098092791668,80426732138609165279380033112810231675,658865095573719212305854200108931993081727,309522350535433726526887808,305890702469599640033040257,9898816217095866442381053704083332,95841589125,3060328028448395935792596391814,3451289533056739598930504159514702003320640842732609575717703628298119,25476925075620123726895114026456970,2228553227175809090344280790923,307100218566825491315857293,256315296808249004001761166,270822406859797336212019087,3109858921414632362678089488272,3050424501049698372588841572242,22717170333585195676965467746670483,3724005335744968292979558848404,1125473186273193690495435806302118689965776031868655512,309522645611320897482626971,309518217924320449979717532,51428221655725991758058055738214846313403697402784631775205278,4107742508908418975,3451289532253270564826926107091633348307249896361513879487763388471200,3451289532253270564831676299650618140312612334173336296832162650822561,295011108088942715088803746,275661947511497510402856867,3451289534463129191630604808395122275381529065003357455359960671492004,37045314008291889780646,696982703006230876627884922818824138954663,295012731672674566862411688,29856974723800044570495395249559465,2436538037945628872629344212906,1393961417435988952411282937866738337585067,295010370201160965587343276,231612120033336201279790638390078347298283267334463436423848501565708228269997,85080409585200949090504828480282990518,309522645467177112707241911,276876482852898336196401080,3451289529842078773913434286380891279093272883049674820615127889221562,28272963828468518978327316737244326791904690743816544748121900956264077243,28272963871258066103686892929634991981377894319882017973440935898358650812,35126023839124121130943,32764840562511371802561,2357267556533577324573147830210,309522645611320887280113603,24989077512599129068293971209983940,295010370201167567220512709,19797899952564673418709661704132551,309522645467170511610943432,309522645467163914541176777,276876482834883922386098124,28042438110221288937422,231612341010567037782454008515972244519425023619622840622424298899624699533266,1361287663909043520254777381361671472125908,168822178809387606603971444087015479254,302267909669627256764176343,14929656121781454110424799922886618,9817300338970560732908300782049245,3733781917667420008022474758112,231612119925499709035511998202376252421367667881213503561148684946614219347937,295009779833293012843763682,67797605706495997293460516603259197412,28272990846016483809989479394974737767634197784578211459437637841987213288,2535609505025620501427033479145,421300394028643904358598289305819905609737829791386965955621328880,58490900147502390790198005455315539955,28272977366041141464049513869700100436593303420802622206707494659481311222,2268172147088005049414071228410,276876482852898333780482043,24015403004543931401038843736168444,309518217906306064357267454,421300193161343473559325471746326210958501880938308377371695552511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 108183163740996174748413116062905243978908056599668059149217209722263396500423693144295273580263684968063946671605837279210612907202008791743196049822157036995023090768323066755890552726695363627068866917737621469761038644120270776285313859359292433524208893347694197775415607566327175847775764546283366930340290802837301142327658112037477849798638809715313270780662251132733417250379656252383588564794090358475280509204350535409666802223166554515361950837918107495646112262749329902180870375203739379778732077225059217146057054645641724162885803235340935792584664767903727112868665652785202732122071047502691022240125438503652942564575121236551978770592325249991261835036795782455425691180403478864834917809706816114087741206829200542364389001402528064399854083209716981617727916769323157608854722027148985536580849899307740396051089890755975481298713987573979339283634691481944230454815552562047645034294363132755528457668778188750900878940013352367004179471403235619325786654288340279996510637401939202205542644033029399995244428229077272842196044460971795623944018307297103620799266901647414043634640444055509048318008981502944582364346000463613037553756663893148930933339774857079280222230051852481006018736363439847344772716026719291010028022033161164413060692697189138427373362936260677465999325203373921185149160930937216590735018257944596681063470490249552417392454768888356380822337434311721426566103966748011691231542413080870928012223159658247777866662059667810095711960753903323344963817686000947016623313256327694974472925257986980254890012370533247954932761869209538555251758306318750578018243425320855491642130270272140704117389764671465472456255874977030917416250682305492267822832247302129089314721053766028999924086773992769576132916333561392952645893524723628781997073189384024076874147181895921456574852818777265627082336237058923240819311833233176194352989414252876731037627732185978980207707579983151275432603573047670863285676441679129128085564652564978782334079915517262362884455918531419032783140196918646730243272065971742879194968365440995862354676364077854322245309793529878331496234855178152024735141793337856188471008027514301952177595384504704867162531230105744854949811038489516602500493387862885082960329658046496153699117890103446312502247161002486815734835008851327109109680010894696149874439282940706214543633067516866743634402557891028962130779673017005883815691739658958338990059999717561548533882245168039668983204317650824399771064371979744856408791397815247416695074717353667995204779827484913329570521428790878818204700916153096299448855530844632633414218253324549917565714978827613846808560596457782918089179817707068534555985895994134359824728436381220680135139900238167705266755574949635272613656612306662789196713126167216373317562398500932646524277455426256313574179285117086096632855858654563866504772393862215784777465157634886818159442224868223203295725781477131601370837902798870474308726244831949299795963510744800143748860904893176942842004486451729591498925567692409068682548754382647081747801789886465020567378710385319343359346272393796209215591475678945350625977893603901362941470913459499160390078925940700829955744517914888604390288647550107162893307057042175790172278747727449359511984140475398776341569890458500135703419097535110733546490326842361017048925809190882295438046065875198915172582308833023994286672648632866334107405269566052498028981081483103525128164550289002519363853771162086170016840750580465132195779523486507698405084986649070675221767095249993410023082418288007670537676059684267750965529977534110366885090740309130808659776998997014221211637659056432088844974612445235194341115681383832560166301822409561400342151156286929776443260933069709042260664769723286695852776810102255221413148785593482501235433965335690497019226747682465263728322070952913779597243496671333142829422829400873799460248038723509359264272615122038305826276336752835543864169563752489152118118297760289063857436656060135608142320688799836273630998866706948)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272977366038730836291795974312005131324083833868329207833630218346993665,3050424501049752422387882268675,31288488311733822855173,2693894148418124077380078540808,380830377250577804051322890,2129514395926921905593511450635,2287990063768852693607158781965,29856964820279730287453196325001231,309522350427382521721100305,421299991288681059658327519126345696396130571893173572625931606037,309522645232919560387008535,2535573237251032038360120006681,461828407020607583086942234,3050424501049698372593137063964,3050424501049698372587767830558,80427868191265314913304215336900892711,73112408130840983329384587631895943211,555407955725550533873889756378362844354608,85080571794990405781694210867874371637,3451289533659169675139388175457084648829263419367567216644813233756215,2535592580064145890017490769976,421299991730135566995162140647726627762825232565805777731909490745,73112570400034631188710815706995169339,28272963864675445174543785133582703989175189102434065719436489606466803775,455773889440793453876877376,28272963848218792589721685045630842841530700802053506221502212955287492673,24340010752750362402902629859858505,23203690676168342795868127764093002,23203690676168195185877944975693899,25475914804104092455817591959492686,3783414369257986177419018442831,231612341010557164152459146118513847560341772306937768929796758865407569729618,2535609513438380730910772795475,28272990846017086632468368244510136526862727548885017425329999691929524309,421299991828203307527664375495051994730421241298044337984833001560,374785156793719442013100123,67798741600669224645452894423341996128,24339485792427016597706669793253474,2227012519653604516969650643044061765900387,421299991828215283072080664913563755723940518521107398696090146916,2822633862414487352197232597094,20284568800803837126079475362961513,309521760167585557207357546,2476169046524950453928337152107,9817280530721006149050889617053806,224883226723241147033622640,309513494747086293048268913,229723357652873638582655098,32617194543530491058299,421300193161346467445429544100954151206879282244860960701484013692,51428221706615112457852237708121340868494062499553087537453183,305895129976429699126925440,309522350427382521722148993,421299990822787447265275646010379642105321601423170296542248999043,51428221535984795808749468507126332006825056972935452347472004,309522350373323924439931015,44214974365898902536844484252674918008472383723657,2535609513438380704522493204618,2416735833167915194939288623245,2535609513438380717724418381967,2535609513881012525482542340245,51428221658716223171378558192480937017346880598151607033403542,421299991828203309355433479193199959867358648956959572185475586200,3050406367162404153156858976409,3050387024349290319090063022234,305891440483358999166458011,411063852395152285389953180,3050387024349290319090063153310,23041778062448813709110373809428639,23041728506159402168703226862934177,10304612959555172107361790160672932,302264220284781517201021094,238184952586128548187150503,421300193161385380657452704018191028402525051104937371524838889641,2535573241236087292592080787626,31288416254140858669228,29856974740725743968868964479965358,362686601186334227162306736,302267762492004611255802033,30992779768966032055331598674663602,493671858133208324219337674613453370904007656660679965088390715575,3351078359224916153,3070237586602492420919582202042,1198400919546586452236937337023,15543226260448012701187227513298300060756056896862237934210699401003472534235552061633,3070166259093691409269766527170,374785747035484401603123395,36158356792969037355205,37340623875897427892422,295010370201167567222085831,26861197825991664900297,550804898609266247932789832295062168526313796029454543,3723878398533872664338930374865,309522350427347328759077074,309522350535468915194992851,37783490022612004640981,67797524626382444011397843746247809239,3367337155682124784364033808601,21418937649326357709934685665237210,51428221679674157765768192544145411114580375605437300265621724,1897367392932692749225391634826944134259380064398558849208504296414337246342584541,3070196483124643542324197759199,3060342537476944929570284116192,10385792160306032874741118528526567,28272963871258066103686892929768823679147170455980048430034098042724325608,27585225986602111447124855753578730,307088411101201899805120748,30507259758094297918360070739728621,28272963871256659959302455910584815304165532824359387637357245439942236398,478752777568851908727478512,162184964348604985494857252019271506161,3060334066288227397516945201394,3050424501049698376993330567411,33832128924828120125821589575047412,275656338476170452218157301,470294576908542163070753015,3451292827882724424291598748658477867899162288125969800042268486703352,10304058361208794047365393947498748,2268149173217337386396398393599,4090301392622498481252409874693,25475914801685945668672159140976903,233348511491954676949621001,4209169021769278795304881494283,22717170333585490806856248589949196,196735561181581219042491285537764317454,2535609505025548419637296732431,3723878398533818623346989603088,3723878398533818590357076351249,2535534551182010439466004027669,3050430544645670673623737473303,3882326258719940343936451811609,5709682301696517132684382637595283649372756255,35422018535405181606177,3050406367162404153155515980066,39881383658228796870685496806610442532,309522350157142350796527909,3060255481682175350000681490726,326708294928299440483630191592222973532455,51652612997558112590124,309522645467177113512548653,459410703171512495842433326,305895129976440694243203375,302264220284781502705277232,372357417537512892522469681,2535609513881102575493447620914,309522645611327484350404915,233347625940143951204358452,308311652801468337530280246,499298908349725261288806711,454574999820965605759785272,305891440501511969968036153,2971186666095715317053902723386,3525789856442185959491767671099,3109852876490368361153159928124,2268179400643084937144448981309,3050430545678850488933465332030,3451291182378069026368481257980938764264776746105577123120899616577855,3525793483957514632296224037184,1911606726310196707220949702981,3050430545678742395942117087558,3723869935610413561351290263879,3783298311641415384663353432392,3723878398533908750318340184393,3050424504739029172934121658698,10304612958345950833597208045689163,7789386226204146541703005213366605,33831970449157917228006705197619534,10385792185693475230774514389129552,33832128924828120053757393903425873,23041778062452503310179474363816274,20608176124192823071773857920719187,10385792185695245956060604315507029,85080896363065285472934564519535352150,84415795567515960144007297550290393431,85080409565416877166995646704291879256,166172810535768285987940306368754325849,80427868112026271033429461185101338970,236630168396478300087043061359214991707,70456386216586847059251190246918003036,59819560017913150879960194246011722079,249922448552422045979533735536020298080,2052663664323876836022251746954880496638305,15612209523925131172426983630989572082039036258,9244375313765968602896380110397918853172734368122965006691,658865096222756300276205136945853451868517,23041728506159402204740819974920550,1198451699891823006217954695529,2416744297419774144188359547242,28272963846573689546160350137878675005658591612908943723862533899883551085,51428221667698613349478774032384417595304333133997306419779951,231612230582613969194357837914569948631877251786230053103004456743000780216689,101210036594,421299992220591001254814766963466250166835089264418422702833310068,2535609513881102575485661976949,93547479394373844216283298964098612305145832708525,3109858921414614328486222698926,1897366484883176649949399928317988841765759411712367263727326353419369229741103537,10385792179645156549684050672261554,461847149182795861154798005,32321794436768246929846,4732914998409410765313405491940431907309776381919142156737,631639182581701491216328069953291956656578,421299991705621623556200435953526370169193572480439728252200065489,2535573237251032036156801325522,3070244840157428127491186432467,150907894869622587603185731867889738111368883313110,2228535090779487476296339364311,3109858921414632362679431141848,37340497948865331534297,212796772756690750714386906,193451598171332083767286235,430393531643407235837729245,19797890041790804217986280237177312,1267796893830737750308275657185,3733781915305984529824146790882,372367009952535204732901860,309522350085058363916130790,1065605694123323202886403400936096342299163153603369450,374785747035486605189781996,10385851610443466391306522017339888,461828554846755158048348658,14929656121781454110374215408589300,3451289529641211518381791832652418522438745289730041287236629231475191,2525695110135119790055116446200,3783299521305050719057461844474,37340209683300512242172,307092838373989933943036413,25975898278440523241983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26798348158399794113613575174390973927894360678529797253707277764967056367076728001656849814938106825590910374435983219308684689320462995511106547177951907692119145173311409968291555956543761986381280213259014226723005451391350611011653588592705377172733299275692446324730053014019093263667731783466953229074653980887660805047893370669209848147316623267923596675933702170994788606420473238704252844613643469724602783156901344038984053084534926978388275609927718724333545717766165462994291552251161725800983987573875343810763456419291391187936895616406357117972321813885361595872617016082272099420867264011116583259357521651602489024343517428455025221631597138983660243766373512702505296273043677071245310367926846115883220054763319749386133481329938110198261413127966483315912230242702842589367765223207642530926932197185288639795774198562567519492618940263500185528870446235736293304697683447161528835614977879704371289031908446589355682667579418064223755083772127599720364849133823896739388287442997425524123103496814397412595353463875988680175055502825228722361222597706245241113514639651309587585242666477178370695636630910520053044985849171540453510871153060403259498897110366500820158791000724558801417779843565452175649293174688254759325133689245454285486762521913304700007015387585612382002023333239468852535048967741184127387114836582910651432239710071300845576495515831748172505685564686824392502257954306899254280505503931641424779064900976068702381847799405814233981873894960962015182696749563043150656667358215404960890891687740506634698280595967998420606766894842312899554173974302093547480094355054769577189740354675943931771420512334605810399674352533541367259403150107517662768265296358268326703151981103834776893378082144429022533013599175109074749760403456335641686417934664279830834229646925197065892555041973355238872506842964325627133759096044997145275464130598239597933307912108099322810518902768256401889310661686028301318149084865465048099195831684989359779976204389686945809620920165066916116299594344088237798659887226680681648500037076806096711306270182932084159027807577671302723813941177266410629012672271732367173802392138671767244498156130967681749392145232200622690125903410372936305369677989254500778579770834224163150081135182919306315278144332629070064408488408555827975238169394643232028428244765728639548248587748991732986968279713288994876732707486002947602821590268605461432081671417453926047822365595046559135961153294530850017527739573184150890480905181624235396925342392206894956682163486356102463598813178194984443863910573605892964699573019706280315058874158898411633771763224894071271781122383777406071790014482845562592567809745561660528908745638704229556050482751773157458575002742937484539033569642900713249097320748571954490424869252833339500099713963656211980130815610676271801293597151244690130911497670600441596767628126387691989893706647986572470685331871682835892927638185737793461644435764739627192610232334230157168912520745495626290442908511086043151891094094787625377237720893101675507133606441333177526549699860976463162368319778096988334422786026118601447495744354556289159980664836226950432004736024027877342020342698828990143750474386557723191097076064910483715603451787848078669282434036947210495982912971761304229195803656451778828880384590409289551384918024735761154977803627541735374145465931819444328272224700871173991005380004599047254373163473191642137650153612061398430585239362982151979165059405375168189231581557355950191757692595253729494327316822764118484074324901578715645476181884921012544709535152263432197768582009306361623807282310029674758268204804233521109007236155636360342881479866210230615944412284044428060025855974289289759438309705548274178278573649991115449245332422097151073975050890205475304013279901981679334250090284690167819633557112261)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307089591747032961061231104,3451292827882699907365600231356873706966579188147680986003387656346117,696978714916476429529413804364936370362887,308309291618191715114621452,231612119979406433109923269036749314734124964154163141920367850382506711226895,13828062750559752122444583633703137888890034708,229721881895328943919569429,23041778062448813961316353404705303,2416745504574472111972686404120,309522645611292308568742425,2535609505025620475032310946331,2535607095586705448671249865244,2228535090779487476296339298846,24988770498633535441563695809600033,309522350535486500937538083,10385792183276066169276841876658726,379621450331966117467986471,24502408684908899866776931010026025,631635859755516942799583328910709858900523,309522645737434879845341740,307100217071619417765321261,20771713137710154799146068446353968,2047307549526969251736977843374402010094129,32322569069099636365874,307100807313386580942821939,275666374730075200696228404,150905753736704127701821282953430936052896224909885,112906711133446840616482313857502608736099880802880,1897367392932773635647611570216629314005962987441179675101638400884721069017438787,2535609513438380717723344640581,473913974660849086315436614,461842574390338157274929735,33945288098829181295176,3793203037191682791815397775945,696982703330798950301011905231397888137803,2535534550886916610472092867157,279811905220486822755186775288039217751,61151384419650298246720488980674386524,10385792160302638583755159471168096,2535573237251068093545686473314,10385792160301605530009855668820584,309522645521213707139390076,309522350535468914121022082,3070273863084070169973710461571,15983806564575183954603471601965700,309522350535444721643166346,309522350535468915193944715,20771415959560454656406689971477140,3050387024349290323488914840345,3451292827882945154548835807581001179679408184057493669190540052568861,2535573237251068067155528162164,2535534551181866324276317559669,10385792160301605530045040577780598,93547390017165154511075278636058065596224834476920,2832594207260058843005512522617,212796772756637965832395642,51428221709593652794732620514768868149957248941255494324362108,51428221658716224063435592711798339198067857310073149333576573,3367314186239072009213235207038,3070244840157428127488770415487,19797969280835569518415182232165248,85080409377227021309897257387905948550,85080409446566170472139975737039690632,3723878398533872686337485446026,2535609513881102575481635445643,309522645737417289002294164,3109815400085126236027799542677,3109815400085126236027799640982,3050387024349236269293706845084,2535607090125460312944543472541,4558194811560860575,2773169452988929417928004311971,34683914569881133915044,3783299521305122741461758974886,3119711666549271614484414110631,10304583293725074915864007892966313,295010370147117773816503212,175073322442462826324345528581644215138134270028623938495991833955862464508936667391007661,187009080116297705736074702537167915300546314487889833219636900498852365106659061619891118,421300193161376398268166660836870442324127819646772082548369955760,421299991828203300219933148716127961067500210344958579705822747571,23204007592449162097017086804532148,85080409377227021162323304798229535669,84415795567535306647334745246839348152,28042221911050895465402,3783299521305104727055732284348,463037331867347931431345085,1257864358263297914518566247358,3451289533056739598935620262700904285790489787942443582517578976107455,3783433712218764044851245456320,231612119345788443848151474641379107890509402647151834092466220521619313531841,231612119345788443848151474641379107890504085248222504095991703429849746119618,1536052456265379777562460854561296912197206240693461929836489990910719399297795186090970389443,646734719248769959362711638209555350938611074670265488400218987460,659898755707339607699951391670014154978472961595334127307007859653,666480773936624431868571268400243556998403905057868446760402295750,671417287608588049995036175947915608513416192364829389322529971143,651671232920733577489176545757227402453623361977226430962346662856,659898755707339607699951391670014154978537041305394330279089707977,646734719248769959362711638209555350938675154380325691372300835786,673062792165909256037191145130472959018334848520402766213796731851,653316737478054783531331514939784752958542018132799807853613423564,651671232920733577489176545757227402453626990378214930516471618509,370025925398398414407998409509600206061335024601606965404577559825779683171278,1897366481680698932004056880262177651839134698906313771662824774788759508119952335,231612119345788443848151474641379107912290132586123079667125135180169811729360,231612119345788443848151474641379107890511397057112424461179408848171661728722,231612119345788443848151474641379107912298108927752515568506536314120465226707,651671232920733577489176545757227564792136814414667965281592581076,231612119345788443848151474641379107890508738438861577800220237842469064154069,1450496945259331361939186135648103029506619321359457069879212341821175387654282430902140279766,24042854730730829704680017027607255703275111859164224343996759782508781420962634439639,1043088254380183683504582661137900982318823630270563836132336839796306977595043020354430901230,2535607092486643554375071112175,2535607086436003231487374334960,305890702469599627145550833,504138006639899615494806514,56377825827973983312883,183777976978065778931407860,28272963854794382233038150348511768279250510853871196041687710916120419317,229719520423821942127827958,61151384419650298246720495578549459960,68297834139621516153703158992063313492944487545024242476260351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 115692083251152928322462421616156189994622924935858636515117686805258737021125040843224972829157015690446589279516391665167452839297278819922369496869655668539898356951120028370555102902687940082343476021410577980819821615976000690427296220931974520079345509186041734710241114820220200038359571433553035280261864077070655554375691801059093518480854038970189852026005768835399453648924712904287394317768714601873923079558523512146004038533842077803591403400184916989441655681465078145783312842061610087078229017735206970069289972469532319745801946066210085015937474704264564391627847742004270623652664217142844629264589977626239685700336693765609532008658850571348767246625158614816648924636921842084941044566981486560843599657927707318893724876664796447401138161172922062223697872339588346508577304819639915564657364832450000006847664655995388745151475102890007708348237047044230851456744139439517330599386786179905229639653082179949204444734831967574314373354196347694206274185725109863503339944919241585609051289261685670189731116864682441853768216239397717019390079694456356026928839518681370732208047940776792862341578173754691144120863534209535742286691606785543271471116452454877165128373538702257468893614258490378202127653835994622577089921699000713697620738394367086428448467330439583527296678788691889536961542728746768406380626161307620572890118825109695564160429168809632320270154594351419962231646746627887730506034848603064520278267078952109918813833243092015631400966819610973257455440611919943681061656217517397085332696025658526917950270792207676797612560361445585225354477292892865738105667254271004132750625812656562335376424546761293570689139652265971114955054836251108143206502354275079216534070181225640155467894365402776790683846410065570313808407060929686701418027545740497178854017997907126912247757547974217681799106407011544260877414581894826454217872945993979281838079209684809944640435554160094058410978418784496230728424194106171875740551738790990928446082369069533238908534994317975397379116479505277889601285216015742882284110646080203212023198507652894644070776401715993300662124468770189288681901690801974386402032730882036874689029412714610092263566507448086618039728618638773328274693005022685757952178205890612664055181850037340881631946347857670692824881180355766699706612013250432167147063556322891909791428530414087629645690788015004086749438662190656142439829757662199776500878055262265828376216115757431903941848936683317781439556492027630423934170581912909742814823149390516766482911989895098346371452875396017269688857883033669559303439852507947124854123701816133863683649396178177283415605829585811590682182402595327111215934883454512536822719539483698668579288225916072095637032171820813341572806386936852219626995641886166871955674010067012563221937891545863052330333536807609392846256351833018086662284591184389324368665347150239146054408607596836306465030465174384086767587147925376654856354646412780216013445701178557182957240126872093625527552877521158446967200610188771353503331382507796332489887134956464384321469113524919793755770892152200894960284141705230788767909781245329444166845729488602619815627739618447292328584218534000609699747236953785442109031269307397358050264587027524068179188647760946922486605435573487638291595347108402732292728559852710421318230763125454758474846653637350524734)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10480729483241345275434079828555491441907427213716910700491755048286802341252190994989074572581910,3109849250008075445639590812696,10385792160306032856728919042071577,30505942512520507732433790361705498,5174273821584839267129660755574919706605919260,28272963787327690899432553056808973131165942023573291197559575971987921949,461842574390338143584492574,23041411556029840726131554459720735,5709682301696517112872505862614483629014391847,37487819466750417214507,534840409350927948496173733795655516599785035807182057692513573933,1709784646780773366659653855012436197448750,85080896283817785163665322033730821167,2991036027539935419265994529840,372361697218184384223157297,642511599809138600658772494793726065515570,31732093114755835894843,411052931922660649335397436,85080409377196797426483078911920741445,10385792160306032874743317551553608,28558900518836120564490359022722122,20771693319791555742423152992590923,653316737478054783531331514939784752958542018132799832046895832141,64474454409112587928980013229250780240,162184315222353895374032518914072779857,421299992220567070993406381594195688830638175042852790896076168279,2535607091896906265157354626136,150907894869629232363822154123395178905048761048159,2085376634133427448864734889298414429510758,3070215825937757376390993779816,309522350427382523064327279,309522645611279106643565685,4129914259935593995654153411703,421299991730135566996054197682245945164967266735392165648546569338,28272963787327690948511328693759050460465288360227559432254801897103727742,631603954388920033909855359428586725710976,28558900509164714169720502517013634,308309291618191715110460547,231612119345788443848151474641379107792486146034336673822903391642875743837317,2416744297419774144187285806214,3451289533458572168761068051195297756813661063327694494357991070276743,12332715314162286802272137536871560,10304662541230549940045854631140496,9220421119245622115292469123201756593450967826067097197729,76735950926670308411697885165700934310487121417098577856896162,231612119345788443848151474641379107825153253258746768733829397082333604093092,3525793483219698919139366247590,3060342537476944861391972244651,1236231628051742389273846571062530989672028992580426927,30992789678531565876379096182627504,231612119844608343069064968797453769009705500645220539346390955794389064391858,3783299521305122723869572930740,162183666145628870042725544627421125816,10480729483241345275434079828555491441907427213716910700491755048124533153648665618931163674647738,374793864665728548914568380,1260185640645902907242815131148271986925610843676155070,28485213949601381162185,2248733440337309546491374829143192973843661,51428221658716224286443044697104570613427991659855689540869326,2416720116099134412839306042576,6277859095409381444669509015534431456623284341200179862737,309522350517419321306488018,308310325320560923475385555,461828407164722774384024788,309513495017302269079624917,454574852247034997724978390,2931588309728621241824291495128,1267796893239991584389442706650,3050387023611366495348329323739,1257893374253856096694876151005,10304662521891426120934952484347102,7302192384999163925776390898785503,231612119736715899652026358437254497285859303187544831997669296670216595872992,10385792168770284481455795869621473,33507134947786305012361049418702050,8276074915343750101992632363326691,8276074915343749669611879468178660,71786750255154611560057517348058438885,249922448483093774197918239283424664806,1687995941230438491508758184188582866754791,658861771611115532760543810088627452714216,2248712171553710565360928662068665895329001,8609111332312869395384153244458934500662680810,28272963839989260419386616606128749853539671565727162190754414897648803051,18421373885451976025779508284618478049950407916,154185746513251787353819474159477715333986458242561161707176344704229866971844832645651693,26861305925578472135919,421300394028679828436137183542602683056423231054663134968701951216,4090226434055945436083524836594,28272963854799404306778250537719551541783180905858883832644158008153513204,9817854989305323991041999526206710,10385792179651207171816620146728184,9817646992405739255553899744894202,1897366481680698932004056880280139507452526112067227698563267953444164048701824252,2248670961509706489121953486469736703073534,2608795798457605038946055301750365125211093873212098158836243062553740508987563264,309519988901836724865342722,307094018911567440793738499,28272963854796591895472601915262654576975310378108247745195287942702472454,2268149173217337386396398951687,307090182457185464495021321,231612119979406433109923269036749314766798053148052124128334497223173383560459,421300394028640911569735509432549652844169164868705996295827266833,31288488529444641348883,29856974740725743986920746115439893,28272963787327690899432553056808973123190249213357590120129986742687309081,76734430544409790058003468433990717315016251138179983305022747,29856974723800044444341829394275612,421300394028640911568620444949369154014122843948653080148931157280,421299991975286958298350410820970307061913441115497304047146671393,3451289533056224596615307851011441994587011651964136429609485065428260,18422321198991989952933288255401741044253662503,309522350535431527503633704,85080409377227024261376313574648880425,309522350427358332196887851,3109852884902137712962876284204,64474454409112587928980013229250321709,13784834429431503059138879030286528890527896429477536602703763709046113190967040655805122961612087,22717259503954093552173531802115385,421300394028631924429677087894599390005165263345294460905741262143,3723878398533872721526152502593,276868955662447781113240899,51428221667694593595555248490501929321771063516566297771416900,2297839181240535336191007432005,309522645665344290794282310,231612119345788444250204804659274141372131642247013891939297775179198119714119,308310325320560923475483976,180784176036588914836150370941794524490,2159197151871067814095174737230,2971186666981141018193452113231,70455412472758985807693058785398693200,147559724025512351499067132704340122963,224887063646008479695150421,224887063087562125901208918,3451289535065510213013846944778603511752448101790539002265046999276887,1802636564730466494972551667032,126291751455525151680679882028150594908,307090182313070274271419741,24340010752750362258767647353642335,2129514395926921918788456291680,81756933848534357692519516704634183012,220050179217480691693854053,15416473547005324375427447540620648,231612119345788443848151474641379107825169871123960486850707799855897761684842,229723357652880235920858477,24340010752750362510993420037791087,1911609144309572045044108008816,188614861694848129923718514,13381296564939220014139919658015037282967100787,2535609509748077049690008296820,307094019379952814336548214,307089591692989750501350775,74375069621602287893400345263159073724001504222591542711787889725766033884993770929026066028205120893,1219695636015569008983264803557899037482370,29856974723800339592255804840254851,421299992220591001254725558534830862342093810781604283457312562564,3783299521305122776650426031495,5709682303027043301730011855023843929941482890,696973397598874853084529533250610395651468,2208744976587955369824660037005,2535534551182082530045391052174,270826244233001597423754639,1222348915910157974425044430907154329578747977554847373699592977288828448835074240507959352724,20983465951640436868231722674930791470932753142024287056414063445722832296,12282968544799613157454879393136062559947869812214151098562405430436171599235796318707728378961325,231612119979408076404818167770789067506702812112400145030501699949540087864759,309522350157131355680284088,188755243744327666796628100949362482626,23041778061239888141703923252993476,113745582667696502532105385351276352683212167150441545508097496131906811256554268360451456611532348880,11419032458558929778302183303047081099953348050,148888626898549071223727678385200471507,691534197289249229637114900060025834216919,3109852876342722333381017640409,664272391165903886100738620193052010520028,421299990822787447265275646010378911918766409859371995166407138781,183777977410464126159298014,19797741476890780271250157168893407,28041933645486076698081,28272963854796591895472601915485732816998343491034566771093845790764211683,2535573241531181121590555876836,85080409535713575534448358878604598758,256313525920782737069219303,373590989558470227521379817,137389361503567804388663238689552427340642559696367,5174360933870527608746875544207670575259590129,3451289535065510210019595242256788424515250329770668304260318054751734,4697651884678758414551753713951897018774818273733299341761746676134207171758059913784955985315468444719848959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 60369993727226747857732957965203870834169948476592232528183534642297482432589405020049707822210929062824294438740960124054764237172279017620971668387065523143454100126525777500449035242502424563634473224178697056552306709519302820197332701397423516681492867969679767271275002779088265554936413382175036818493276504074842991110109879913306986656970442090660334187617713217480534728019496940684599328748164970013248303829106382963694762093338198011659659846033168427985604327819978911066013532508556946527600801632823067292290333360558339791904722490411257700053921135435858477221488530341028762660928456856706914348668785068404052072967935689245428089265315109234688785778945123130272173581521467026065143215608643141734076702340692824069420846198569014454879196739980068569776371988409469328246769871325702401266261686163340355259866123220157346256328286572302870712133695027183151707413583707691617954742073506054211372295734608058075899529780406787138917251701768571157754974630503722337904808376827019860009626393916733515278343948123543004786974472189913493423533381030940511586366505025614944057302480314889275856481869356973868186885473089245441333396237887685480774227355083236128457166782710244794801795572456786401582985832547612953550236651053557696722559061593112555227639385787923891802998699775633762172338089099300189274604618091059778297055806499609556192467448417104734867787754470668126306535808200442752880545690965083790208759660338336617399562371611204776158717724611350269515892376748525724728004117352445381383576666230961049211647171473697369160355590637988538394835873847012491226718822582750860427174544260747174780718296598238967592064688218675261966317843909636584322188545124684252920239403156630479652687273051841173308027077668490184060794466430174593837704784994664595917601090444765038120835118860681230735131129280795623621736706708924992567847067937071739320813033944390410868138637300645514681806854861411134391818762958692594771046492005522109110302776270647884638457041239008509837725526228247584604510752611267946626524415467568461073585861001723941677735111562371212466455008928136468053238216504136941379592763072138808517106701526151614297788278166677790927950322037994068832074320052871407388023998376913131409772194340715899325710250389369400261455188716644112103903985069397132595854915887987690078287061047542346501245661830085793042964817219091757528200613928805436086335093625484876051028355359448886144304973598952316007297345953273608920203649343692301344308358541088173418599514694914578369451480899784085688434990592992318430451729902476901250401483715736034535732092893184825147869689966790245394043184835561827662254988241741779722273848093969906964694235026926004187736755748441006846319744690324401342438226014766115251355241582913468577980560146292014377093461279209523655033953983804430710255377645262126868212899627363315960289473605794690157703543815290592083477101982122489601253398706783113045814302245450219825747279721337403832343330641114609525930895051005386278802327579403641275842945458049220049809954709361849405456684474998327942411195239541513106414686374016333342609236827831891379048095920490315711992575217279551508966426051363523666347643078640759647497600254985237211544474284219609872751321175911708674588830914289310598509924244066450980835613741434607201653067477120657296773043903912361497832755977301651503192310573216923806274232029282905078648734859726913248488468979032544333038682342541091132130942702179125766584482263516051646788716825362007383574396156523747007963933175652271819762187766080089334862956074124177455605688672049383980231980138942261299833899916367184017218025867001807482545537)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [77104392404992857814493172601720217091,45610191050385989741097904225278035365412766825205794081946614166946487814,309522350535479910310223367,51428270755450790099828774527805515084257595719285938228469291,2535607093520453959427827047980,4558181610442858030,2535534550886916577482179911217,2535609505025620461837903240755,270822407454404444525829689,549936186327894802680859423265760572120636,15542781573591737265287209924686247227948422643560260630128578292946103774468572061251,168827047380080500852189548283986091590,168827047122524898430718375735417773640,5174099594354032917807671943572576848312835769,127330170330350115180725131418369741862001025447052219519885140405047874203010881147018951,577740738759210812852592736577330068018700266103185097,51428221688653258227112475362553068390220019613961354825080524,1897367392932140004490296411652578149744954440310642845783908550892018726142910279,315254232121854926036930442354357448667805868199441466481501495369867980202064641929725445954148057253091579375394721,8544978979882646904957731097802545481293689344047841966369571881157862527899909564098624290201564,780531672995822594235842671541227313790510624357853532262295079771656576433830204255272486470309378115658036781900010807318055192970727350542303,2582562669542235554093440057692906125964654199352450801646205548261518479045604632472125487200538306190538251816707989503]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1928247945435214242150771718983854553505155081830783633144896773465974636089959332103867115607062888874122215956075477488422040263636227752976801324920552116289744781405747546699134893901322248830470038383415114930669931852279685816555133855856346605590956368813009053768212598473082926292234920590255178073413045245519861461846809175816923771082834541028887842152255483537047438602604717711138891882054969794031154557656927564796443330860855286741897795853230646529192866597262652110147017513449313133198411330933477446613205981103884493327327212460469203045158304103548427217044347097672535978367309633363641196753034072636372521286168496614211446050066564531882545537367177908578047213460907063028154125643425698913843948370632231658539928067393939927708987643222461747638455011471207067279831961116117800513249089095021358672907040562654372131975390929774238953427414495742462283293959766109167540249934782411044294406264651940110200819813822127605178790913978697881509112076374013411830095758355094128556378714991953678737046680457494333549954109660201617798138566129403311946022455815760752194688795445595487115945151357365379791146911083852810141815056133092289640166100177020304811565842715218642726574897603348363484807070902043280211992317815555731904638021607148018706745434760304110382373953939936365298081540838465307740204879025867512152663716742289407193045685150188795314217445168340555576679657213108188654375597922123852398172163769859470187505960002504789871877256131259441137346426579624190046209832453531160178477555524215374616817431298054553367454331105230146683456925335606927585952943086016814945639320289588375000469503479955243597975241876037135280144905772112776042691255440854976158495083631906655034152840370424284865517011707486724306934028361542205057686851547707270628205057724291455811256292333050927655842752397487164270767401518885398344694147433710741207904179844968555545090416927794134351498285671877337593968682419243274295153893807337767384596603717146418255289338464336328805437685447409823011710495613038690585177590721494749379856671571829117958860335456154467062373133285957573869579517246888732712631044315984502821979552385368186412862271623471510484402950052528967006390620282331544244758365515122615275413090049817212034937063717212685997766251041153024029049977314195659104617618401728827363700426358540235085911325541729764685047941075924524393494149013997273861095008338365908534162900963828912092427933962228085009834480055281980123020662515550615713688574299793805283527453871868438299539288128944906429750760710000369677531546647426927405001098381502563806747686327273716195072625603485137013116813765336815009134346611768625832900499326091129846405475278223654557682532297486185138176155480636932162619156382197762043779827559952290608079313455075385669057234322047092475128187924)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2727366897836616823059791990399261177477433004786986748210308912922815000081539223,766340219020616945754728712339466924083144693229461659,85080409535702692103018822832827572399,25475964284228668315058909844971696,373638685475686191146430272054275849459012964508100081669037176896282315530421,2416744297862550051749986869430,1143519808803226014170177746927022327377873656851374264,24340010715273661994849125444526266,75109576449606548619117630926098931902,421299991975331861840566392699719661581031881612607528508723732671,270826244377184972400435392,309522350373323932762284226,23041728506160583048569716004266179,28272963864673636854238680302337557389237536923696162594035542554523902148,703349849511633719266148204179673791628129433475300654485407485311103951291291613078369200524705887625414,10385851610442729025953329240056008,6459195467241595771539781212216506159085988064011274302765366799375828524163597102220020344698162679333920990,51428270755446405594916785142688800960951375901615144167710946,696978714916476474259669130095219375120611,51428270755444944093279454239770597276118659618595488235167973,51428221643740215670635899486876589089513178139371448453996789,170160981320802880477821166983538057469,276877220794718876200476926,3723878398533818643129607954688,1350402616338675437877422097699664854393093,168167626293144642125332160143993217286,92966700782257889250566614193658855334441364226045843352798723170226665995644700984841552392622317843,29856974723799454148540266781778197,4159633288820155353185538547990,19797890041791246993900453969010967,24340010751541436493220407257997593,23041778061239887655308564011524379,598938176717083698697919056325898242924829,309513494981273472060662048,3723878399419406447471489753377,85080896402675740247755807804422824227,2525631031014832946906865049892,2535592580064145857029725790501,28272963881131294045084589273163829133924498408913583446666151498865877288,51428221706616208584091128910033653993811022226300809449480490,51428270755454080485607063505138902963999164630492771230589228,2535609509748077029896919753005,2535607091896960301766819193135,309518217960358054099689777,31584104822205691109682,231612341010530827039387576178241469131023610686283861753355357486242340446519,1257893368645937763517066944824,80427868191254431186042182980697104699,18256298122621367925345027650789693,2535573241531253205581731504447,309522350283232149005574464,24989077542822274558659703529972033,20284727257128865654763462301917513,421300394028679829532174208559985749157183874649857610300521881931,2535609505025620501427032957260,85080409565408418376039506800398016848,421299992073426532001301422794781600281725670651158855586183291217,9492781785312724356031474748301651,25070019017977687357384608017162581,528176726389724575761953505603520090120535,2047290268588636417399457410917599030321497,421300394028643904358598300195520261077661118555826307302344270175,64472426158248702742460201314458149226,85080409565408413800796561580231369069,2228553227175538874366638170479,34156647478486546852604745595625840,6277679483068554071880756671431138578900568091272968315254,1257893376615039338133457248632,373576822332854843019665785,3060342538362442688308166009210,766340219020616945754728682586587673544435430385230242,1911606726310358865399400899052,6277859074216894046855298041238809915022685870053392622061,2535609505025548417440689431022,3451292827882332012643493985519980275285970489391926312830834093302271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4416523825824857402333121049710173575957763166709946501175103667355950741745438616110528770090408475720354508992497297734424658101291148056677363459095372517976342389269904814101833803069354430825643653773051739086320611123763509657987288987967704530651014973970766690774816800746919561758922240717707655212989865302299391838315491206195398841472405139697984904761248114847005680954818603294149106753813628000943090548795663939519504651647121999853334313974842360090476398705508807399390077095470560107779567620332368374950363743981773982941895146242560927575990051773327566476361112341349275607705683162992942861937415207653292260082287671188082228890649001262373520399719897414559380230640333186943140472940331052044019944977877402583045155999020454841438019533787919651529363980423181567343412052262582554029201337582556205279351740080047490901533484482157186405735067535072831843657638258755807636081750729279964610715150800651726746369195876344664986518784833987174891506903166262159391855464089986878030070668327207777153682939522384999777427808777581000771507318756141191233437728109876945095810970360879454484457611498355102797923149595572965042999903488002788184959613973655449819106542437279535636251368619276833501830510567999866859676763889994064684224822835506544229290681276285490478347762929546346509292743629964525806645466131287207164733065556823622719840531395542746695752448298278949557943644880506030282053917798512345427377642133694010973269725915734248360238425174856075338344375580838957342720019638274103080187255310748818587462672157821164513821133145124962425208481729145162948325467476987683876968421349708958276668620591267911365909034879748826276668551860578276069609842057473195126093608551715423241770390707805600871842443590414043799002524605393536088056318831680953088395331265576987888755796515040181613534213040240378549256284987643262302850374928609126429666871804291194734458125756793161546325844403422316887935538610950511851651973838874545244886567464404162410241163180099727601260185699696705564781904572993266565138548195164790304345474141538839732935872831458909749833477293847376644036435322077112264186007204168615874106950699188342750375120082874370019067924320756497583755055268971908094983471483502759844923096857504667014239424421879091841335452936746105277282303406584360330266089248266807136395446220103748754424779412540839589606813407937470025760322330148462687646009334781139968702870369742960169228042709722216653847375657692023916655950208408492874864970830332119950656705757472210518232524285818905269783921764077835265257819278549067546419038264863644633150908904144186045920368084260840606343841519793172324932858529609542816543342994439830097713921745138176336060174432320731271375853708019878346975191273802312568379005968355321589988436847527611545977142354192688409051659244572946948243265846340673203281046601302121872313088259497784481050308966422241519022250521448593695038027917093522475480240171484471800262056794359809280434278388212282554661424934115841621730411367319365583792741016768497161711684206217828)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93547390017165154511075278636058065596224834347625,3723878398533530386368936190570,2535609505025620501424885473899,3050387023758976494331505844864,2535592584786602453675776189094,479174069358306724394671279733439860450057,3050406370851734953498916987658,3050406367162404157555710796555,85080409535713575534448354480558089001,3109852876785516261938224767787,372367009952535209028395821,93547390017165154511075278636058065653401587721006,2535534550886916610471824237359,290177175950145438522712880,30107896884559181423409,34535439787401395217202,275661653156333624854225715,34535655960183509001012,166172485690399667443894345171471868727,78947109283297114180018510523627362175123422200960142626923325,80554047327556104455560472615968524777645625194742935462224702,81357516349685599593331453662139106078906726691634331879875391,82160985371815094731102434708309687380167828188525728297526080,79750578305426609317789491569797943476384523697851539044574017,3451289524820274767997137824317501601951617796104353200401094363751238,35422018535405177447239,79750578305426609317789491569797943476384523697851541997921097,3451289524820274767997137824317501601951934718427440200211180022309706,34978161645170424456011,1682719046561462775773788944126773546207018607113957104822236780889418114131718830054336242509,19797741476888418943878138688873294,28272963787327690899432553056808973119199968998332113503772386675155673936,788476009184765108830539698756897724497801277345126257661787939376932192891064099392092327233662436385618,20284727257128865654763457466508115,3451292827882847062849906964580665639756162795562399764000971276329813,31287857904560194233175,41525058275378763766523317253057599469730078746221299358198035616935748448,2290135968987747617317779799736470312165400557472438238394052620902946802521514871,15659694097567212688447393966236541,3109777922941762106782305297278,20528215254728510756178784722494338,1393958759223435822679073894143108028834693,3723878398533818651929459991430,3451289524820274767997137824317501602925500305893806026068696288600967,28272963787327690899432553056808973131164562522584409129199330156194440072,22888965253016051315701914646644844296532962332568495420006747248123640497443057935241,81960118116282720946659689446767042054859784676653684506403722,78746242027764740395575765262084716849815378689088098835800971,79750578305426609317789491569797943476391755560202344357864332,78143640261167619042247529477456780873869552566419551522562957,81357516349685599593331453662139106078913958553985137193165710,80554047327556104455560472615968524777652857057093740775515024,81960118116282720946659689446767042054860375044530433343005585,79549711049894235533346746308255298151077070553856244090053522,78947109283297114180018510523627362175131244431187696776815507,79549711049894235533346746308255298151077513473903183049171860,231612119345788443848151474641379107890519372424997981721849350862047321760661,3451289524820274767997137824317501603250058478469193163479165779977110,421299990822787447265275613320007519888370365255222720969906496408,3451289524820274767997137824317501603250058450662718522552598630146969,3451289524820274767997137824317501603250177337642796533555749937652634,79549711049894235533346746308255317967790138442286841080488859,1222348915909868920277120218546252675395271127506231147221638536358886077569793821985801905060,3451289524820274767997137824317501602925490415674479808026003495855014,177062615388101972892967057574231326844069741376886849350489787817549256410936114965259175,78746242027764740395575765262084716849815821410904084275569576,28272963787327690899432553057076625637002678395292801210466135437499474858,2786652447526122715116660334723709751673732913850096363095224182806865052902237100,28272963787327690899432553056808973131165698505883269072164202114242913197,28272963787327690899432553056808973131165698505882058965482715601347093422,421299990822787447265275613320007519838847924291180236713990071216,3451289524820274767997137824317501603249751441532975748244426063258545,1108274901235137699446087259995327498376391890981667380210576311439733771189216571244388328371,3451289524820274767997137824317501601951845593999347360326848235054004,1385311794016627807178595873619002928352972332031217863452415513528840441899442191180595602358,10480729483241345275434079828555491441907427213718006737494986384258609327477572529013281906205623,28272963787327690899432553056808973133825696257732113973420339254008259512,24015492190628864552934718363149241,309522350283243140362937274,696982702843813119293798148591810379391931,2416744296976998177245586826173,3109777922941762106782305395646,2535607094258431808755455009728,127330109414415238602084793201794801439204528254175925148740537419530990906122580020601810,2535573237251032038358509200340,421299991607497003937065869906613534134546820863271173852447024111,28272963787327690899432553056808973131166509970665950683299493152803267568,5675490073426032464224671951430956917267668304127384685472240538264562,309522350157142350796563443,2535607095586705468466754135029,70510684550937415233423209538836258511889088345951285554881526,421299992073447495781857765706865747019634548367271717829311112186,208713946784002256839533280177427555324,28272963787327690899432553056808973131165698505882059113326919357333316606,924931777605196521653293104582951053025647876600112127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 89986133163654892092649611539093502643527741433063412535947572228193966320656733406681505468817795767876880187394836726188983622487204478171382392842108618363189068410123668794614952565455616894782168283488038409743996066071579168148412549479359766493614291699942512544196481376720993907844074088807015516587890567248820174575986586807460393525640836610937183666211722296828561644041777625139814222588763542048496918829391593941441452807312358720309624952855979930769697392367687345255064320812400732147203323393025309308086647471158293098842393949425333068994659439407716604644400543478649334342034900281884430186123826306179593092263353709887304714924940435323400114159603031809396714747047612168168390152651477970075151766629609825867649526663608996203875444313553767890196750129068705225965272264664515180842063425379934674890939831589639955984214979575399356388897443586494054260555881205741667095463204538812558939230723053121491742139803345872896945079477608257399635095466687791585866624970230962100498477137084360751396396070072492809719774472865604523003907154704473165151904389276635826274594210701804383071836783891552669353404195554580147371451517213882212620464077190043196519310470908981895090142544613376805532079577869117336972270772649430121178463792737646675110375315309399702370833075334177863947137825486351239185286434627723824425451979202365298972406102684746390725761189132847977605276914206406627688030241081199699798166392713700636034866014534439786445059471331559186630967226469676569097766714970919953236707136891120294086376804907924134796599017668036955933493105044013823234698334635950042670935146767047482759203283561744278610743552954888641814832778953682021091294943645475417263081082624912259290254998026711927652634292878398409329970506302057405853053779904941330630630094080456195321441878428100627328357574051211376892641657784237581810196904107163433770418469346652020155016891232056718931337126708993208410737735684460757225866117413043677835344849469808901008017381368755214151450123653741446402272897628332851586473715883162753280622904401569986000478419540777777276099706580283247610129043950779717361511621383838197553296302830123315305633307810414240285406792048637026786064386033517684333579070606169816864661304448388690967617628301079038175689441183686345706435030525162083240580206650849163644508154064247457693830025457494603463444413887559701010776265428926991838563659343267885694773373511630430830344197766116246840966483511749791324665866867597945147569344070620138345123128252882699975607100634336724981049804241364546572882260870372229138873982071763661302887596648900102016901901739312385267552444095842423982818020042265353964419235681566889882334817734691669741790949233447282985492163186642633253070883568435090819421670453014745227529750685455533406602663689642665211179829077186539181585487418034600174375035807058121389745426428174390820961012030793548896578145310597692477462147416379666203780519196617291159350347848152956156672856673070738407234105791454675115524638200680439693896767159839593544045857841154476849275603582696484524825620953763885607508187349498414984378250343864197030841278706463325226075306447510603259467601752403480221)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [9710658087145292423504241492706945575082704257283133973514,65288135907095696837911832738727480053684696753806403526861910,3109834742898240070094595466382,421299991607497003937065869906613533817624495119561912585427527021,664272391165903886098524758687232152708462,2535609513880724259922824275317,2535573237251068093543807231370,6277859085909977613941816537180744615459807144395318666695,1154341480712457417853775097777874092926423,28272963881126271750659150735594035385860648799036634021890732651200292351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44687936540302911978094718808504258233124913051674087235425787179712755323101361084798965610456666482859301040996348316844600809278519320610361494944818023157462168754614311659331390187093787658534046475600474911211497921791496353196333150574675787714912361247438647536085662248312115174410173883032044484242027494910662151479062513860382585745961771931108182696635600570983838810448272839243515162600458500701715809807564457705334632550036056498160386827710762951944832608705340901660665653701630903800618107093338488326919598145108921003209736218894947198432879345253057255169362378971573298643098505727283203550062367907486258006015202197012179668153189682420611658719834882347888422574199462989924876810728805574031728529138573990430094504484201120816560313969149054443591011201525314629416591221642318419804102995394274544469202145495450803923216633055362631861671762425498147990488707715529686593607967429793743319766812308463212369274236868475757262205153046268023349329014003408359632698138555267278812481298909540054556323315889681935767185498023948659879499273933514461499828525495999728408268977509950332397047442749762995112716149831353727624918653833787433576941342547985463743473548387765000544286467892126370836329097502548874295022559630641669925697001540980128323908603074464390256506837657820426788116194461591880425699234962622997925129356488861336341112139320611510428738325599634767118220009421700591634234390760735491989210629362746613979230313226494378370006069874751658665800468714760579671502628085532074223123289264614450396748530256400641428562894808268658141020889754985733957602138566487366813103408834322621365790128374002628973170702512922555695769847990954068518782060251711192952564535349291992014720169991349888021171464286778889182751593511742071677310125692015008607177727625514939586708604263994949381739819005781877261701024654907956857005963032569041942846306961512599865542076396317431300017669375657272752530924742060875376824317342178440069830237096734523042152563659854875076451741026032928095575414451015541066361901895131823067499764632313301324430834437270659481147669073833858275067171683145876066556548177701086100226660862608295825782151807754140260350306519210149101181250489485063936632779884974913428413868722231712468937552958622207186076045289916283772717642834914496082006963636408303568925258751822792683103020510729471712382271749414930916072536640042004128494363314548137641717758038540774620541086604901501870283264688235309262699434932793976163175657980137826095949369672751353240226538781148850479465739241692971086059843760227095037536399093485067165330908574236393902763349325375444946327821561771998718754212291633502170829805110272273760606579920858407975712193333210520798301373403556445955136297130889524011879964585646946143019667367998126733414639472221816839821589094192)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696962762638974773157689732799422651573769,28272990846015881085563374801159026312705143165886880355281417958543762970,30586943388243852857990029369288352,28272963787327690899432553057076625637002678137801273039107038261166253751,766340219868072489876984838484237214305603572355999563,28272963787327690899432553056808973131165698505882059113326925954671683405,28272963787327690899432553056808973131163020970313176629363128978855044942,28272963787327690899432553056808973119201835247453014036507186919511304015,5675490073426032464224671951447309080639771329334264457398062750148432,340167535098403651747639201016077850546109974835147466989546031760449973921621,1328616569487780441114256151419234424530775,10884026937243897611336003677233507154977892186,37783526058001260554076,28272963787327690899432553056808973133825696247828593659137338838405785437,3783298311641217184497502234462,664272391165903889725302217531119676827487,3050356800613450082207563687777,504151140505478731842332514,421300193161406332745014682823220518920853014611397752419798919013,421300193161361429567505060694662882871064414912504602250888783785,1043088755346280022035754715499368402957492964717826530812058159831273939441489962311443163069,421300193161343472463199243748149022305735838106735025602367498174,9220510940216683921071290508305798694450446415355091494866,766340220938704222168011626071150616962025873365444571,28272977366040940694873700495837456618974725173666772124339038645248239586,170161711596495793151819082650747316197,2535607093520399826047108720615,15543233682904839844044368200288943382036441318649488700020356112955298869128054876142,75534425616265475239374602171875089009650320369831229677774839,20642754346380052077451286816880150561824028649466945870099935057038482735304185882616,1897366486098382823597572135698925146066102817751496849983799623993481909715249147,28272977366038730836273834484564617667185090058542682220000389020720572415]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 477433504001413736547860956137872487990960458682507213508909674302156839472907694466263409753456802542632171842407357657738651898229780121309041950632721735134666782324372619222601221277931206016294361960646622708215442893483321949003203808740832280575447312326284744442331345979000436603933333032580040427477884992281922249755075197527085628847786215864751967530904276431021623714903287717580040541916542166401324086867948271623217396738957337384067706569610291462885873070898113276521561896832597278941861908368617083108763905233998273351291770228431612031791718753068391354021061064675232407351306030511763395965406817332962604716788683164478538326432125533081637041624808887827710226775963365294594462178229297362170470121094061520907896641443901380693423336719449342357205118601754211383258570314975345767808471515983252161235817986751722356092415946872566854872924666990991830216615754281313412299071444672119439499966754653897144277612129312106543636216876849408173478508270005455167482446940659049734336036224216381121714972017031122769495593706876843433372278239445603636926439989464616286451959031372764449451573569387511750133176398425750641344531992527520414404874964929698521546508630306797276577025864797123637839499375107393488267577090466478218148250559139871556983084317168840370341337808746643103050369747174451912095480704971038538693870268121910707076630969221885378814537745872108862305846330173644742940714307244882679502793399465954230602329986274227798151215477569260672262593912299335967396950030518258867167188118736042743390956934253697265478810145230095410248892538893948217353540787881379407210411402925796866104173313367594293765979135050178624115219411884522545413728647222918831435018460554448414232794809121880637608970679884309435560445200733631397450010413728759363014943971257067038641205476693827550875827101642600888701688003225539475268671291134644118542756982968946550013177692971207059540904629398445951676938022304191246904913486644654399370909291226860454164800176245316117747580362563773619850128555818017395584357542231542953589604521549563334883173532943517711213675901990259684055429531523058938772654379549353527213719853415055098150506176495102848438562321578615960225557919432570533414677518911364800158204462118428296110105368205070458391047046431634980458947527607483773930543690995340606563930866880498447401099298654906484643840622508560093231268725771432738916367166123392221861416390971808551842521595039325791830675756921307093060781588500975783449377981310913937680084438812957180643241334613473559789303180095566181644353951988172290274882034257653122710576617778583320123635003081077492553269686057795296883985501222417331820228343496895489091293144383882390208790278292582274904745056484533494063778604861985932161078989398488412002764773073975974802365782760500685073130176860843086652185371870765735157157782122563877998077)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2786699488394468006095741050364296026980587971289456058967687031901133465134737685,3680454020056885119419312834991504247418489886955036009038759632742683,4090256657201417730233872263455,2535607094258269659375781161249,6277862089296600554284063486939888062580696523536030149015,10385792165142769621223325504940440,81087938364829725631864089626882386329,33832178442429691468968392284318107,2638514562193012605002426082299427676593111709519969614863234419783989385964956068,6277862089294994873403191189597184243691241886339724388773,28272963787327690899432553056808973133823343072321980558865896230621424039,30992789678531565426005931521190312,3783299521305050683868794792361,24339891873029890508270741239015851,64474454409112588224182001187087493548,51428221646741044442736131763970694920073975295924416110045613,51428221646741044442736131763970694920071909260588160640264622,51428221646741044442736131763970694928537784198800127420705199,51428221646741044442736131763970694920072499556398519345916336,51428221646741044442736131763970694920073385000114057404393905,51428221646741044442736131763970694920074565591734774815697330,421299991730102636074894391410447932785252050253310889919280589235,34683500108955326228916,34683752310534458976693,34093276356190658505142,30256281531265033841079,34093528557769791252920,32322316867520503622073,309522645665344293210204602,37783489987423336540603,6277859089929151718092196623487160976866130687997540477372,276876482852898336198142397,6277865082452355221386813925079926666039190044797084019134,280504588657459513487665599,379611415068972046080715200,309522350535453520957974977,461828406966557793710746050,3644649025913052998198540937667,51428221688637545969441237134418305704215819229984852194798020,51428221643740215670635899486470851765757316183512710691334597,2505867515848834523959157991878,51428270755451888054745105562110835350911041707806091801700807,34156647478486546852598143961934280,9980015230933755707253020429003209,9168649467737186072363105460234698,9817854989305323973027599137679819,20528215268028023045654385540901325,22068380863841420268078161786579406,3451190793542352077448729139781744808819277762859681458103780218677711,45610191098106224554237297559235175702015491201920352273818495491857885648,373638685084758735744608754197448066764632311764292303907280703367489443506642,5068976840256196748843178375617382747769785003200842206804684426750419,169105443605545386618480941603882193402462442874904524346975212564548374585138741801789908,189993019534756425589006996026048840359110176121512978099401114232158821686826800828590551,205410039863459811495823845718600286402223951063715466897245700787329446192723288268089816,2416744296976998214633277139418,3050430545678850488929169844700,231612119507556352981245920182584869046192442461639012762091992081551800576481,231612119911955552988505517102590095351486902566196179100200579298105954314727,28272963787327691022071112097381618121070313154959425216563141721783183855,2582561435374282959608673052170452187530535933303595676159527539583899699245201379718800086806596534789740303660450458111]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 81824324570423465100712736577798304505714312196960128690605282107854684433238037897144175987642358864852827635504918570111476791463688420870021680845656563453013975845040760769600002339005103177898763127126201248830370490917840671086025516695335140751680015630164671327463244568321921227672636341462084309662412960669283142858780480906803311098411270752865877492511143153092936309010935405098147135842480878809352835302084809723599422654292501028049475737543221378522199918533831463465225277062151807901804594742479088124006109739161918458353561202770482571456582941162979773624971940298499971493092787510524297497017990684952597971206927377322382431356195123253291341807235160324498444170094463721191704809287529793790099733545950001693338300082230221532293288272839185968902084875427653591972548916919447296676181640100139603241071718357604497817316200599672041040635613670413070790325437983841571463417310241445500623831753750488246228851403659595348283323671536083575945971052796959800176522755219260090663171680194330773594878395595280829309473501189074711495551399518036291668953783146675796244431119496792389216259987780639207737326580956733424829776950025736507429262772230286354031552815958314458500816054019576916646480198684083776145280221623123819096329237145618403917759502210158900580570236282144800502796221100920867458746858623663019489076869250569668619018971178148176427802270728394650798178320997873439702685056916919330497171687264777819425308382501511878658449076389681453768221060971217833722929983838548696479609666155986919674886423092910271519370150840134629806379119678759345305533390091355567166649177118265254675141298429159816586755397360400217824493716581710125682902587904026842293847694394005716371198884429720081064172324994756318501838161548027622099046442267424391357630830846453840989445686057995679195844853727663742331651915286166723851583151468254109762022763745674758756672124008223530202008001546603871217008234723807710096999240197675401730764460369748120239405626820057399486991152191476222361933677961443791254111756133960490879539533724830098775656758459625442910906448325764387959528722147415045948357282538027702370551949867992003114219889351253343423640194991152945681767860159400876767867370779504663121816042803867574845978029999164230715646148567453082493698108763485751609393028951408594310826703439624904824079344685902769372564280582753641593195968998273190766396053755057062253525050361921132571210113912568020006882649949110112496698496224131299681143472331213248233689621875022760777208452458428267294403460191737117126129808304621872685605029817346851540980830313989958527187460899094129867656103383554739456652087599400448030520420871286782446024907818501887390908949634906795791432778371967386904522910374211745844553918883314606321504746736630318021976962368293533840377906869424725124581548761081579046834801028232384837727933037489369736092584458371131758699895105520416077736127127446562029351204028966644113663928630002371277928780079439954885074022755171565816)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1499385808691359028009628832169929511712386451685717884034283106711663791218951155489762847416,3070244840157428127490381032122,421299990822787447265766300520360419564501411421228594732308278183,10304662521891426229021343541242798,73112570400034631041100810131044084655,3451292827882797984077560311323679068475335864552176817824344294468528,3451289530043460962915508608061981280963694640395538719209285393755058,1257849847316485728441354595253,2080014540567569833150925644613477519567798,10304662544862787635142154567592888,2535609505025620494827547569082,51428221535984795808749468507126332020124864446421991329016765,231612341010522599516551912331059803219622693697734274597746288782168208288733,231612341010557161540130452296838791844283926795419036879621088806883072322559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20536758980903692705886162465265248149008847645876573137104069294591962309711818941922655243481947242851497189599208395519318956873451378787067215870374582487627582783574974184388013047266754186507347746235674498300210850118550683316096389780663104427846941413157153205843484419081779787564385041947095717451906352114003670393785510585465460276334485627639727811247140996889045120564324988963193907070079198430650951301975349614432496561676889072080648516549494672804753578281900852013457677214013366122102781132962026342958013604607038042578284953994797166415033284495371081396970936080127195778600010478490617727395261351102260821127218739981862219757373990526661748430483804986800080080730897598142611515008708613067000310581270208834628728292914160225947250006661962914788608728410573003695507215565908871241656306791564292704215932254778877564165505445016982864077171479670967203213381700066633931264827818217240981735875755209893029803548276961023349385783194024313957619731315405952837105404417927930782414483058822562099551276678302410588776856517620423770913623165384953405685375433072424810142710324719511940392902234179056714324165522834979700754778858434405923692378540199753793312227666247238268799869944481071778997407622342156856562326447758908897916778145967724643207734778410597577406518979348062535657493815656467688442804164844294610915741305544330187866268641129262099381555941852394366964795279591870387489144917783905286735435575930135489901788100985184726261215457976097480179230038213413835600417975076820889213417648454387898114463074156255940872401961047379096666250756606663584303832973634418279857678062769170705033973847643051629984927750639237099109369936797176147022978327126920325299363266967685679757266616536650679653985640677899427064933326121614538644657173167749464299579088643092931139589273224499510068133368971936657204866518260050653501646602609427033610666476023322563108091188645109203791964091402720224169227225240224993771353910166739536794151847102453728387749771754145006106831985491860694565375285966686116392827750270626957419801433810905454703097078106138209570898528912158291787207580060607557471859979092399891939579791467078552448525349493264892334019338712926981006135825919610563115390784323865728525366024954178913744200783690875201969823246327457097245223710957418682494236032605103956093146641359099346585367447867231518782546927799587453738996238389471235242790108804620702403429461356849294770077688376798562400838213279185280456591363652323929537813599940382701229609753784812551576026159336977269103383806937620078075720034593627464839015247439291410318979052412937413530604763379488091413277927698084643725928268848378953756080882696217496401461090849041512341493837117704085950117199246409181798088029214931417675976176222142595075346654195563045329320924078280937551451753411884388440763740179661518575662920)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309522350427382513131170906,85080409535702688561225941883231546724,51428221535984795808809362856489279306217533920095307000360294,1897367392932908451835190187822104010381251471887086462908769590382842855871130984,70524992486200782791893515200403143206188139228521,154185746513251787353819474159477568190465272403342558797028132521460761123334163151269228,3783299521305122719464814521710,309522645683327904588475759,28272963787327690899432553056808973104578947921586702079607207258088844680,1257883702847082989287178284434,305895129976414305964141971,3060848108214370533040734637023610599984548395041984106066544618326441344630173090,16514582950400377801747430264880172884112475612710658812873623560785277315733893950887,28272963787327690899432553057076625637003814418245640357027580883785657768,20284737160649179937807856760139178,30505942512520507678364206554197420,20771604168764290551527236701269423,44215688136759866504015519852659247856565772496305,33059375960545186327993,51428221646741044442736131763970803874514796229952093591875004,162183341597361023010535305821434588605,991003284187244638862894717990110289997246,2535607095143641321729660595650,2535599838342042629388156317125,2535573241531181121590287445446,154185746513251787353819474159477568190466733949657612653091986742495242533511321039056328,6277862089294994873403191189597184243691241886339724389833,6277859074216894019622737611484874355281239188572620991946,81091264709727376477944521111415107021,187009080116297705736074702537167743652066271448565743178689978698332728208869339915496910,28272963787327690899432553056808973123187652985686861417703783823526997456,28272963787327690899432553056808973125181494979364235227059494414752820694,23041778044314926414897535674625495,455006387412003478606071118248612620399013418987433432,272037975254912675455839706,51428221658715127535794180961058578841245049191180040964320731,1012801294090121474262644249982644925148636,44215242056519685328851458433137442761523709423073,231612120114239083768902396567843431155158591162295937403815762467263903870436,20771693319792145966167121294962149,27452034149688306281961,28272963787327690899432553056808973131165698505882058965554784189964430826,3451289532253270564832042254879326027838473889752929851855819064651243,421299992073447495782125374649248114606287421644544472136201711087,51428221658716224063435592711798448152512515311115290021375472,421299991901802010355940952465663203476062819900280199407874780657,51428221667698613349478774032384526549743973476404266490310130,2436553755900015493228981956083,9456343595365762062888801758948661618039729661,421300393930429484598279530520999261290372552342976251646138134015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2760771393100595592355347309073715927251603978905938438399994088488563389253963844894594301318241013440916920864677924931145379871156368074805935922980786468639282860084559355385232261840380899670067583562009252574850377043111535199310209437455309156830752859473754535891300233222125002218697688572151468280601190163598009407840034430238677095946545239712898648061180286464351128553094811999877025225777448484611240650434301068659702850880926599272715890660850628929265674826329014404933000832669172694622224408007023161946015135429970112111113247317947128276779220295825698941820681929028042044222423107217314317116600740296515507205797578281985153849445885663560101467207061538270738180967752583234523891405251554616792196302182384349238152723444552215917125155554103073676370139873923245550957294122147478302907946179683928676933107788223471547998658702257448891018969000198940508949748785131048947833380253185546572927031120015064302659714713667747707201400326045553375097779001495736133104019654036853962407523546353136161215153050293357703860754130563819605675823150053218162676039884499402962949023245075568331240411120443880591160065972288010392106721097512725986074835027310750131473193372595327169503040991148659364867461591860444285499690654831038249982983027330443563087303729756213090038264497435678845141369809938664790275933187233091535563340953246634435506274684922180797029531360555815216595331697116380165758196874021862199315834437616074317939875354745944066261104293123129693808762881698042693117874338098905635017286103036011490857517323328315986874018200622808231915664709932387811603120666349165388636529840298141236835449444515290791722151792696305776161546591388085225060288711199137018603444524059399670669090925612551542432632156814688601146928958450466167844446693250871521212716756906114018421302940299424051572668734849941913211718641890615915028875278147866881008504599900915570431125598667388473469479056132146655651259710061739033157814001528161935522257768290932824739177193207793366809538061132864551184094578629635988611496293397921197622550875741891632882935411224655488156036481811341721366404152221081785401719919836444635985986936874139492258563649273925857275589950837166127690667856246301693350448227923680256294737168222672114031703611441340365447212300144581701415017996133983459393887467018817756088125542430445881464312217597095104405017411372399110737082578767681418408809254691207784029532495446472734965994856369013477664269591977886488781736419674922621992189633285356882945881756153083271213945400436935982418176750196013888207607199205476783964232073986148250147948625482179474397871621782973335545277269215234829366612579760564764979065378864374050693085375177463352650160385098517460059049432312000070855297928229411714802838203716846733430447123392557798306871369112278143974498720063899093896355651485517411501351811315421701208247814890506560306350256351827488077391585089203974353968621737786809465282740078588669483142)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1897368297558362954162782380524099889121517646019246705540815491962074665019944543,309522645683363088961089176,3451289524820274768001157533846457009293500008419203927492253199380237,51428221535984795808809362856245890398225645334970096973262644,51428221643751907906747446537118320519366756146425664877539128,85080896392775852466333774888106897236,51428221535984796031827711188858865045597023836788250209169253,20284846164660239679069400882589542,204718312379353883916101288734026805095,3451289533056837669668942073757752105990447897853566776803902906347368,51428221688650701134465031047181276293064662663268776510140267,421299991828215283072571308534509521998678687013762229960397205356,46493614684809119219520474089840513294251712409057717950164782412794179508,4246612900067048555107320642506108203265173261194927111791661133082572,516739859245094201834663242272545047657162894960035083580418568146,204713769079951099720172693027241439188,25476251595120958498462941500420053,187012601611310017582254755156445019381079361896084653040336705779363927196566550563532799]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 32060731967152013697737799997933425963657753084281269001285967723458642448895274688347149598335917294497853152412743673330558871899306865793494750750785407876919481184608626291447745807345742498054656854851770386771355652256491882242744702065029040090839548899589303164859065554429496402396742864436173044021499253626480398723454497344069524845154390523727971399610248503314307306599841615667493377627117484338355062575997533637722675187295417564830864554787667755710143803006250602458916881666861610383803852923965820576597617797072571276478301794911638237459677832310731585871488582724802286104575344931318561570398580223596726473697280872523515489711430877141482534400780134621318583867983664073975467932451937324489820896472199718002249561081936116082730267156337152699272227908870561162159187887255868510917373868339136837247918251585866253338553738250702085915837933553718722064860333589027955226303419959560331293982141689018657173192672205073058589122819767556738837747215069118394154566081576917391769318951616708558650008919485876549834540370553381918225143310775119355317287449690634739372097953730343233517240817953654332118819803621393217613827388474391874635532169055067867255940760514886832233417141884781951902083370215985557442833594022435503647377091429638560411528160726499206210283852726949237278779735434192842863668749519091375401858585744898740680380666336807661258064945518967454912451934247988633272532407159553653382563895674482418768121649735128189390674874250909557514201141003060846684091243480387031755215383211464585943213184585675963075030273656226303853342173723398059727032231960926753443561749477781855917682461488939891643380286560903363835380019511728040565671304982512327148494244747164975936694389520398530050963604518766520798955415704916403978935635947497083224935269271082431569302831713001873763249664148593785995975353811262309269453277350656201406876426218874698977953097906058113619529234481122013348956357747195925023562433723967858927863654393348091734293319374933291648069884644164145407511639964344841817820309390300074286936262148645439192455719647487610118703410092909625828889799830391004314314097064646309331817618021885561118909312699747974112600745937352241050248934592409773211465122939039870442437666709249703340935125590686098180727208985487662908484228957929667852512789835074255532550082368660186697655685850994551990452138901125381546942874269944574488903086919255010670399820523112971020409875762937281002183371574408505074160682141515613802635723838465589669371631419302457269692509017243158817191968450110668969294183072331842674025964521560198924654679155481853458910185088294892159084599388542663376848305458641126902550101608901608323936512044415466509730287953177879137638084413438429629883620217970470003339463574862406299759999650820764994366)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277859074216894019630049176758113016531089609028100960551,6896603640647778808313998771925290,421299991828209296761864801156156559705603881118513719260701176107,421299991828209296762266214569730110922151524047421389767808823596,3109815400085126236027799712045,421299992220591014409578371895964196588701159569220490320544182574,3644650234838872560057064108336,10304662541230402149902887970320692,51428270755452982664522430239217223444546376722389211414966582,442485446296811936375320887,3451289533860306691795148654411550455150065032098265581884889189757240,3783299521304600310704133353785,5263476818994392836648084941240071403140952388,642526221317092234733374724950148107415877,34805486457361886379528810356420934,309522645683349901532934471,143573987278232572819075323381236412747,3451289524820274767997137824317501599436618821965499922441507590156622,27451565562001939149136,188613680544789860449136977,4787213231199713579520076787790172,7870416797987228882221728076181853,33507709397909322960942432741175646,51428221643751909021811929717617150565687676199341811773649249,10304662475947965276921743354540386,28272990846017086313637450881408116765732988215615630112897134403419287908,28272963858093226176071169489056028693736233451048275084908346563685167463,3451289532253270555844902196425116316998336353600087848860680635986281,231612119898528241023631911644475957895119344640510377734569028603896650969455,421299991313200988311958722512411493242721240783495330008147603825,20527977556941898197378797335851380,276875449691088621100904824,3451289534061370121728741911498888749794013802185673350918910118375801,2693845784153945568554172952955,51428270755448597847372781497066195631972537069670712550535550,204710523230803700404811102360695517567,3050424504739119251528302047617,3451289536471581019706703955643644435346304795786665324115347518173575,37635519740046482911624,631625222361430574600788342190643834663305,20284846164660239679130973533745546,6277862089294994873403191189597184243691313972521064640907,9655496677275328908412272786715023,5068891273617481535064238748334399242295975969847960028807076951536016,34075567362503164062262327970935185,231612120033336204494034597680902921023535939901723935258549428917662687605139,10385792183277394244725372342645140,168827047142374256038339982980547096984,25151990540258574163035410297303451,658863766021016652439493640068185622983069,154185746513251787353819474159477568190466368529570556974216785285085298335598904832340384,25151356591633120091309050243625378,7870416793151525603732425051779494,51428221535984795808809362856002461831422686077158204577165742,3070196483124643542324197962159,1556449671666060621696446325418924392783193729728307140056939505444478685074578655396789793200,231612119831131667173141192870614230081092151255020058974698243004454455914942,340173277391902832775359014937047854856028805089044929073203965371970321560003,3451289524820274773988199303437378771932267084945997355161358964273608,10385792179651207081740227404804554,860337513745595838724704586278439310275019,191033302134710268515529164,10385792145795233600474428411097549,573444381059212727131583033798739356435041342372427238943342152890151086919437265837213470027941770375650,1043089252669620181534132313305348918284774814250887359152819730336018760177687029569343664639]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 139820116799195127194898097441260703147804074364122949936884819003731389842832477089540501784864377875457703431235569347973194940054160592408312939892175785114159963174949865399604771683466258119963310810364513327484696967568902824994048967336208023925425531936142036650285842479595565716804849666653237127044520482062975665436384727484285307984816716581098189837470349777236178012524788230522616222093762939784549422113493698908330195924889358270800955157794617912687422449630045065129100558246620021123964906750556032164344246904677943307520020883576064176032857123888517648587373725599542720148355658298358616491571151878369143608145722052956161497689631057881604217970756588998993714915930983062247188370043027090601873062564293867501734756031626007134681494942795116831533032513038251840406216125516512424264752578723994079115594686289215439320989509576570673399328717789788649090085522328103975730854213243173687780710432405204120731152888364069607382497739781568914257809488317745791551897999957885623245228575594512989718863158996857288147897612766801283928301482421842272776241409419558646359947128432796135917288900982342596764788051985995889861954231891271435558089562198646632365579410109887612187176600432492072151343542434358431471540369235174344837646537727237508687742858620006816314686481111412087879314700720450746641180729472747597010712914454867599769547486636343244171425625102113440229146923316126031542114829752693965758335952244397500891881927359865508914840713663200708754966487380298031943800417629731800668418630906390529471950944477570992064386428282131128392153789643497327526300759213662982675005517689841474376713456307120644886748481177075204252649203007041781635858331194096927090165339836336241171455814811761523206272216344869409452436256992371728647778158995249685267646865119801104056109664407542594592061916857254289550803975511766206354226352137202591194019844456915250082376892914211120584520460591508776199692510955070529481681489676480970846161729630080798941146118354908287190973520156926927637493332807546886102493470169682096284984023371454438992652871511796871387619935290445517700356027700662055782154389952192289153771975570674826933204007959373191930798605289235466950021092017564018799117030149953997675800914120673748312866545523897740265837905714939923158272170035621898851794481551621568830067243372454692676866076885167946832274188420593886114720974286320169340473458622779849200241525804644512583148594002531242765687823696220543627633856802240860676226849990454811812409733287321218576330693656299983334494517327466346809110992861145392562091649804339979904355260702465567427888723248827741579615580224881630965926861601454696422576502839537603992922390247120993561317702228101802367268870890383969591652804943808129245705356620553844707623260774002503068743495474427211567174055411587646827282994146953707523618299621928269188003480364875531645374256544288101325600734014268241474470034537973922805152751223767467478688874407809577265319521286352628483171919544708631336)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451292827881547359958601542502522288735879675818230731991324407313028,286549955661304589926707845,51428221583881128270315331800571108422529841757155160441139846,51428221673686751468250700778729470206326116923997017087586951,51428221628780285624611409613333087384067810183641457793348232,51428221628780285624573294664681046221900697655946870124884617,421300394028604991512128955572597358467599739096788185101291139722,20528215253519584936564141585773196,51428221628784670352492739358741888691756029231489452982317709,51428221583881128136510860609387369573315532121264991405257358,20771693319790375024679627055870607,28272963881132700361132476497594962446175768312387813561399344832311636624,421300394028509199213696477352276432520615814090851273268624503454,6277679483068554071880756184623597528989229042649129202338,421299992220546113790900882563785413432349241743219865846975738703,51428270755433251857140683270541556704177915854285407201440645,4129911850349087022102288151430,18824146190955681938067248637064078,421299992220546113059034999411830223142766940911401576465792676751,340173277391902832775359014937047854856028805089044929073203983386368831042448,10385792160302343435849979581477811,9991724854884362403586470919998469620556772278,421300394028601995799147825661317182698421780405995037490415055811,51428270755451886226056776028632064779074061962938853914751942,421300394028601988856792008219105670068564663705037582670842704876,421300394028601988856792008219105670068564663705037677230990734334,127330231038720426623395384629526991331266158425936866739917616232303261045143371525174271]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1067538431623657523998176088739122596117009808276381886864597745345253107847745607784118744436885383713232110068134090043257067683621940968758822433916716801066485210860504409571650799804796788480393593087322461247583007566709993675213037005841031224495596766254696607069925355281701638047684763441892679823659016885081268478942440963919203958922124329402302959960559863589860451031103355058506558039541870016039271796470663631554335178921212239219519481987237297431947456428055168729538548761358591269718406395482976137195901529782038382413125644305039906270900022759265652591744945252903090156431634046760251124283879263437157512688921529438929798445107824207510913628898218285729368094827068094605566408244874946479461032724078916854879443068262437161628133441969757177068917175120807148528191803143964988679700511899065532597834034271155707835985859590252071348032793300063386859404783063853739476920331330858481558338656293739352736133063458653100880264996953013024520809751234354722059847288375912561594832894977088003445573048082526477731270243134782707097032923835408872275702013716448472165622734567755129217539245401048723209656705033147747681438090099044422838854700130232099938832423316636141472116974376374752666594936280607060759294051745802202424567949449257693933885231657067963828150977844049522029240728784258504214955402200522730393084919347860598445532568010614297755484995988773359517752482517484287372741311891596430804114252893049935311142803349591556971474046021392069471931005810011154015833289821692660534834435613789701778239932851829510024139404990531301159911370025229953135319483161288389514763301084614097442800877734326494660882481418479579236353516192147329386617488539135309780647778809559228166208247764205460218835039378932429265485556478231407442444912915774432650358662620354310133920274295095346064137611728890697963540041332709981286689322078006009867897151188014185664904759469775616014476938411038331332291464121452998106635123160308560899031854117340775799148404630460720028034368464250259163894328300140062181183577320862796200348849309376316747011526641800835101710064587172979970519626682724580131540752134539096879520851218179140994039587165847085446665572228414224468595655216164210237363718021180659981242558208166145931317028574153581692497402153786580764914703887556407574662322497552248805232741453396200333645412307566916886683353149270404925256341770343169049936403491909864754210163965856270192602905921583027477353249147856530876048084874110258999439667071603008533289912842982750291165103445569982000112635023436910755067750950516210627743527676943291041369637036550346478857755837605711271204868589641510603184679521951696821027042893339297820127480302771347821964695512765065419620671652363264710799067148806067447767331126626746002964872529041806112776892060919796069114774120177576)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10385792160301605530040641994404878,1101550599577359461250133751666523394742754878183453719,305894244352561382026785816,6277865082450348127092368563298529871115324111134955844654,85080896392741996492780444898810442802,3451289532052280712650285303400266726473904919522270744268373086352435,28272963871256659812188876509547950936455475352205215260358834878217106484,4169529558383587914401835103286,2535587749083810445501148443703,499305107032317927720137788,3109858921414632362676747088957,23192507267426321483033080569586040082899146803259176535888794799981626176936565191742,421300394028661868772687023366930540923194069907102446638457074754,766340587072142928882225487011375029747466037961864447,4080390613735134761310550111489,1043088257476616078884478235898751069606210453373836292699514368603631018463763635556649186566,28272963848219596132303607810062505806026255040621259621484867965416813831,14006555826428095419675884380261888324557976840,3451289524820274767997137824317501603249919808633054267446281668244746,231612119844614930511323178152651936056818751173243811193246129999465000908044,41525058275378763766523317253057599469730078716491395602235074952561603853,9735178015799146645237975045141350522019595177961198269711,24989077542822864854470062235628816,5709682301697815305945095982120036869661144341,16415341244740042831713142445031170426273182999,430395450176852902573913371,33507808469375222360948313726891294,24988770498633535441572496197596448,28272963838340742853232423495348619453265684172815504829258593261537637667,84415795537790888402028072233670948182,84415795012872878640482996815865197922,51428221664707285185482181263979858599881977023000547641701732,37222684198515558790568457725490541925,80427462463830568860838464964860360079,556793401077569654847172483235984010456093403099313561,25680462072491843958171,51428221535984795808787584784519531702299844925829609814406556,6277859085909130158397695173579657604263403031186988512674,231612119763675845917393447311693424290126321920390963069858978915684753782191,30993740453963455133054126676391347,1219695636015410572000163440503516098475458,1219692975612287873178114798410320614798792,421299990822787449092732588281060501812398758435309310098279937483,231612119763675845917393447312424175108791773379482901965902837383313527059919,231612230582587632885760610172486790475589769620449786750732402047998334776798,127330109407004544890923519934974288467216147423508298096005384349751010523435992066995711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4415121967045153606164799065973912185227484375628385959191046137978070001237106103601658612387566199210953511585560103228499166495600914664578721504655056073090569685459459957864334966769642175188484132048179967579212377131314672594036494851008096940149577449333426228997287761290319897983855460161032214595446658017990473134601584696520446394467534620183728430691394531586108284648887244609885473852831197006811707353199312800940698908664725843261565796297861485818216757261159583326897719873068959541339456046927432126728859686753183105851294581335377526794066192781166108177322033481460193384846425883946577226616158751097051341253776733726122086595560241151194364271481847887883218214962863144293949363219829471543427723955608914387171876353104353763959828718861996993122286497559650550493489454937844779707024351319691158469328528395602042766450961199492007679259307330845809110757521740157363960083807386099350721649607070290694714978516430644372155655104638946843316850646406734042978298844481539946569464628368942684433429997846008784506156985403860694785186461208887826522618963911231340357966087471275005940266963166560764169291846183073545156600556366843246741130893744886040872679172772030845503092741187861521796127086718596199411076222964376900836633779989158649421219058208118857766288356073332934785568710637593948934750979242478843325219937635108115193710651888549533159436815614838982076674736301792456358532095073673926822873910352504571476161628350954187604254099439873684610701500614726361258162698388974878171856662276919325135344622418676715926541813073966129402730558483719395943862288552141535761033861408733438366067622366862833601898214576352045374894356695323177367978868730370342362696724270731839328239914165208611386043339720716673806785460318049686342916718255745137765152759899176982438205218002804565997101430370359299169723080963293789816697766428203260892565221781194971829820473463615180255606070265504670954136488887715530637308202256819869683435091045864943595708448341384005900745777323408938940744368747955276864440479149613734071915427102688480729390331826833997913112083069856520229848960897392235178037085040746604141948819142115497766122719118253771981097551328542890618786142106138524033102151361695491716877225389858693644125958492614918880961385153488112420328060733416253163632363164205526163157860238865206428977563127650968597318348718016895835387551384922611649353516898503916238327278400837600359221963506770157214163647129956655385246883767683913768941397125699632830282680273395837392138767064968858921090562818919969143788574350045404693077759298346731493980717268589632943690494867986785857284339440933129820401246757007943836871949055878392066690877748328301400265099958474275446805228219882059286690223145462710504191477908893080994491243249628065374809443415268975788944110218100740082758907374999441224531051188347325784589223495461427481333495220840037399871991484993821717721988274611609707367810523666539023178259832591728306161665004302500304)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272963846570876914160376392465936560795450071542941329055340602747958817,17282603823243938782465081954055715,2786652447526122715116660334723707193912063113578968076641554824033421381411976758,1897366481680698932004056880262177651615904004406477319265622478510802687346259529,8296868196532029475842405599631920619976439386,1897366481680698932004056880283134855415134841034334392718755802243492760800507506,51428221706609632718769281341333200120625109865240199454701201,6277859074216894019630049176787828413177217194143453198185,1219652428235001984631138418733408810907501,1219692975449741366444604713799916985300846,10304662521887736754154189502429039,9991746632957792514431095884694734409816651633,421300394028509199213696477352276351390977399483394942950548911987,766340219020616945755621237397226017901490364025845631,46494315645067969693476341473897057795494877176454073921952092393697097600,696982703249619783403615970047619809851265,421299990822787447265766300518366333904579999042146745745826822026,51428221640747060317382210310882220382597870605290832636852158,127330170330363685007611307936888288436151053747500452024018343117786957280559106525640703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2076211817801521218575735275931388985960340112046189614766161191200108412646043002736690762670732572045824137105129986895294617728953771171486870393986474713926078135750481322137604087459494449677266478136950898023157150798523971792267971674102577027957654362835767875760683749020385418132552167619215650692424441756683350494662499172478300776097118923222436482942934708639854211266128487782918215042010060312318521054448496617919206545740867778042689224360891926411302400463184066511959851361102908034227222393463274147412246191785584844075721227370824221692301513122795482340015401129946774890478609626701434415065793768350580801258268568053071378701982457912079705798201135925173506045091149956174751145411412919824493013751293426849226912982762189403451801494244478431271980899021204321831046022552259552983540976920029518451454062671789717724145349578823690769343192841730809109990967877917755283927280765531906030498209183820986583306738948560842024502721087014904187106383922303709095933517151438314793638167716146577147685927201648996410042409644874258483312602903195798801281549607957864535008857269004650240578822786402795010136510803709888528615774229938655827729312950740132056644795837877742710499030291587393783601320291413933192190831913109107986764610642736500251913355007111712455502187273623213012415684470589362006157433188039657917422120550344642292929098875907266451583681102711312584555898082994748959186243256521495890024986324111133481851717597160882014129136384856695209126081428296728858530975241469342762493747501251776647550728500526246328873795985990954400762307428758092423020879976226681102723710816012383161627237922335540870907946226363363826750584370655578450997876522050309105348593795411557983834775411282254861072064181054203175819139688753410045552894167174230601643896471083515858362144418453633871440385840652007866901483528459926774148060572366342514669866197244482431488640551435777143825148044645585696954336928298319786835932480365184502112811052776706084541379980260823700882097706119503532344045313907861697668067648539262490459193684581580442165236280805954380232973182090073237405413816237989109376273355891693438612398865909092782172154666876206409351963541369872796061423827661791467010916111045534050800029336426081294485489006344313080341960214056908488493283068547580099114208689510935086572493482134594005872010432916439362790541797049241898621602088577247241618403492454621134339566016372881405360586779546332899388679836735259476163882911793390565720793955938841800876056126319733900236672904536914457324657746219926669557712819225590144998953439339206982396409507925278676925820183318734086771548288209558259571004036497020010516036796588591662751348341454148482158152429140438507960425393109934573073537647462972870979386282622747166393707007101799160649352824713843243652139816223679262904835124874782431010989293692603373683212684919058139129551231950116535402632)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277859074216894046853968650983751801879110103072920483951,943036986223942941346536722370201067551093215532856614554249182676426208792649843195350530395932557719671,6277859087372059070647881251695063821509179995419225536869,28272963846573287885259954992877767439648151848063374914882904390666467772,1263089635436558642002489280615546101200131056797346751996341259947642386008568991490067478996,51428221643747523401835450505131351771305053673426324945287638,3451289524820274768001157533846457006778332640574606741635236736317933,231612119831106978176244479207883444045042333180284897026709148937998713010672,41524357311820869487703744294904307002944676134241248266431614392051612159]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1058018372367542291894743551969957977533490787046414226126749797677293082008791997479435326234156476692168466361627973094470502752294526136757499715688973004224601491708285521886838405423133165934649416446157317187374543200297266225244259049528549435111631744457518277464822143120614781103898198990662707680564882020296669688074124236347085019679880806842943460744191373879784487102502756423596249936208752830013473844538299130765450403289646624325812136260277479237916954432887099639255166057949207621366703480512464103581547627611212764933141001911609177015931445146281318250662973729224799109461569240699390327146112226122557677686244640712606366954124881590513023122068792634791950538517406626175844624601449778614143757831890088546350316655454455653010355217598791039353742362827157295916970215067491660762061149550868826664477586723969976491267569538783667266440516156553801677353975785633851135325116583425540303790320567268035903385658025899134227775193033672691194607247973754135984011353576555624937835789084536373100593058880196576761722552300146767781640232568994426821135354416499136886966519355724635708775105454522088982578332642153174840545317356541764844587809365899894747917310980695099723007044986842486696834818840122306438413502420707395714519864228294228964408165384838798146916365260200783331166876229502473119633752130014520310094681753857685484978278521448821048557476688617280144716207924300919934780361741819946497432077260612351028691881482467284308706027556726342879771325648571821328013341954819265586958393869300340458687566602892713841942645077283687393157109088446711608232916852890676476984287500282287216290889401106053533017175380762011827577788500813467013844090141170242036263743373965590720381827462471670626410888751865735262874979460612878165961384276203625453517678636897398345421484813178337245006258539854804752245790578107575199111472598208160034042453863316224784304969772348445219710139207261049368343817539583001351771831943327863231747242666675184590577103168355945651813186529817912247825880449170359587807993523191644444180992572938818292579286646841170847475918175151733113155807297432914906433567902815111992272198033413032039985267737253906609556588553565798469114447383340206760996697320324847369040389800286110870322381758310233491891427586963948414658717912813626259811478718992354923013661407621964190548683267018259396860867567523833615631957807669468496964709286838017577940808145906151001971590406103998127319613098237979199814386978072779433518675460353476527776857838760086301506210798182562024844451018540602980341033861655689439429193061975152446711862363501534315923986357130210483203406788194454507431201851688664629728484315251390516121184135386522465161123202247612745571042759265320724597034853585825476935394491705873158206177917238563000)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1911606726310358863198767037012,3828733726726213638289981908657303927174760415329137524658004468316762,6277859074216894019630049582535055692600227299183834872418,421299991583010009127642370724614459171621501567756162199495031399,3451289536270443964134442361199638449165687718704458857318508813269608,51428221535984795987226220791797618732302441801147790210284138,28272963881132700361132476497594962446175768421339835202528569944356338283,421299991730135565899035912649550331664833562369135658349901560429,5149771113417355120984904236782332938747650689094655431921778318785137,28272963838339336659838067299058310148342976390620682118026068407983028850,421299991313224935381929418528181421041259412879731997929081584243,305890849016480795949153063,6277859080063302042262248945671759216440840703448716852008,51428221535984795987226220791797618766156496965255057280252713,6277859093947389174610685217193540150182997495353076792106,297430878387744798961613611,372361697308262978403547948,2693894148418088044185012943661,2971192718694023007226758052654,3451289532052280706662877578607855677898002756568531974076083088046896,6277859074216894019622737368066277569018867447452514302770,10304662541236600490123030164847411,74126295150520143353392624246603874367563306671725882177927988,618771586945336517192770797804856292452366332954863672162494757685,41524357311816852019975488405282902625543531605502254448737808820469906230,6277859095408890801051887374152348136552879578258188188471,6277859093949084047579326750980389553431738332148307245880,766340221607530615362373443524023977586117677954808634,6277859093948370423732973771039860410447013584580115872571,6277859074217027856773000937706351919293685199801142393660,6277859074217027856769677299809420727364653811627405523773,51428221673687116888261523901520217877283698251269788554148670,51428221625790784516029327113169118010362686406357999064365887,51428221673685653691740331332669085535009457795088412833135424,51428221673687115193377662235587289219842174078108068765678401,421299992220596998161541960351756908554250032135373109761498594117,421299992220597004007548509675368581368989363000505188385228766022,3050387024201698352100534958920,1050904281231772643206916975981043654507338,51428221535984795808809362856002154812614158084349906145164109,51428221535984795808809362856002154812614158156407500183092046,51428221535984795808809362856002214243414829181269206254402383,51428221535984795808809362856002154812617699859212057841482576,51428221535984795808809362856002154812612977456682793622551377,51428221535984795808809362856002154812614158156411899840215890,51428221535984795808809362856002154812613567752493153402075988,51428221535984795808809362856002214243414829793846716507011926,516739859220394682032469132685864060778822476638053284303485188951,51428221535984795808809362856002154812619175562691562179574616,51428221535984795808809362856002154812612682164636038988348249,51428221535984795808809362856002154812612682200691221065087834,51428221535984795808809362856002154812612682164636038988610395,51428221535984795808809362856002154812619176319397460016806748,51428221535984795808809362856002214243414829757800327302003549,51428221535984795808809362856002154812613567752493152864942943,51428221535984795808809362856002154812612682164618445191756640,51428221535984795808809362856002154812617699823165663267765089,5149771113416594988228665647921265828884965708201180638285469287103330,510157840991109857863849255955634658758891533175446907256052693859,28272963787327690899465482517136213437318665897713104072290320675429301092,510157840991109857863849255955634658699460731914198297184970783589,3451289524820274768001157533830100191026659121881748450930088544615272,28272963787327690899465482517136213437318909445054449627799764909414824809,628634169118236692899007037099763895117648515501821262155088313194,253323468170416505179960995189021934609792983956946173818140076224384697252716,3451289524820274768001157533830104843974186600671473882429071108651885,28272963787327690899465482517136213437318665897713104072326367068929178478,42186924961108746143569228987771009670225639081584074150810472356563565423,3666974046723309799521979818135186141266876617751727462762648021908336,421299990822787447265766300516370139082054285670543783278976875378,231612119345788443848421232780379592826013989018929320542148289231197408115571,38874086714649275525600546173878037453048619917864293275518723520004143988,231612119345788443848421232780379905080006903235498803363611614604037094128501,4233132926733473235209987134962598385413256605895709710930879051545462,516739859220394682032469132685864060719391675376696574647206853495,3451289524820274768001157533830104179360188693705984891306620352379768,3451289524820274768001157533830100191026629405275881247738774682123129,258751222353415701840440885111304180290415014974985331702718753425183977552764,421299990822787447265766300516370139082054285670435683693780056957,421299990822787447265766300516370139082054280062625485286076758910,1897366481680698932006266738936869624564527422726284874554105093458694588217310079,3451289524820274768001157533830100191026886901640198715243032826788736,3451289524820274768001157533830100191026629407693732886968033031535489,421299990822787447265766300516370139082054280062625480883735149442,1897366481680698932006266738936869624653730403522435617984133743166773913293568899,28272963787327690899465482517136218881836780180114595297119225097170336644,34236113169606016660444390234427876344348527408677424918382333461282601861,280462239085412488482360444800433163012906461711186103669737339500195501357958,34677824935800612742840214609613605973305398422510411505412771761121311623,3451289524820274768001157533830100191027094896118980314431280684841864,373638685893565364487265221799611713901702259767546499094846624160027763981194,1897366481680698932006266738936869624430635817981440273643467109467831476601928587,28272963787327690997551187462969087676768910505635322372693550000579066764,31364986689341142124871531795720633756128865808848613669634140114029951885,4179213033399171955620653104788559124065982319468037519382152309488526,3451289536271130635877749918484795183693641712399743505636623774038930,5567650286757429905046004381770070103758295299545856021637644800146325,51428221535984795808782140266973344960772845881696053697624982,421299992122454426187580517945939406086581157946452178852990335896,3451289524820274767997137824317501602844499430171050547764886421781402,31364986689341142124871531795720633756128866125769727388308650584672091035,31364986689341142124871531795720633756128865808848613669634140115371735966,25256592965416158620885011055444682658533971965843927190321576288810484984333664172965,421299992122454424726078880615036487882896325230169159197057792935,51428221631775632739650252274253584126518019394164411690564520,3451289536270542064802241466298821107925321526254890966376805008063402,23041659202071154730147572651277227,421299992220591016236678426011578150574722557647300748505519668141,1043088254380183683505797543780663786643948666678071175955744445738550730417382981426530401212,692808846853763728543050775321161165078180873858056436447796181950,28272963787327690899465482517136180764894123895872733617704007269467634624,28272963787327690899465482517136180766888371121789490966970109169903451076,28272963881133102487968375055115946207080234523854395562249127326496766917,28272963787327690899465482517136180768217599375091322601054919605047180232,1897366481680698932006266738936872182683052716275953526845173903009454217558113240,421299991607517962236143644514919871855128830682293825372014689241,421299991828197313909226668565682156987452784093286654432303823839,231612119763675845917344407455116689732668646858578586141315153990365323115490,373638685893565364487265221799611713863581325126988158551565845422294417849315,3451289531047748200720069821832232809357395485461640063765752505613286,28272963787327690899465482517136180764894285749104020134055205727969524711,275662536672268805509135336,658861771935386468185754054917455279078380,3451289524820274768001157533830104179360188708213537394492345903004653,10170152571281382853817159777621700499999341551,231612119642356086316999131133292040693198547495683919184880025545497872481272,127330109570059708854596021031048393243441993313841693251162116583707302677241983763364861,3451289524820274767997137824317505591502141499233636489858112887897087]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1155799296091886725525319684310117014370032384894287318254495704452276762252875937309615478712503931059140652821874610976624328613954618206002385254808897717272828712930048772235274564153419150692158173757148052158300460638637004823734812391935463240009757525686524684099385244361715091312101090901791285761692343633437894641712585513973089811932083595887203963525781812829282866638607828943553804675149942166083108179311712716172430975399879009909754577754963462305526786030487917187519805543461978900879965465149651007687597761791839283129774204999718328066256562453891792146689546825852525823731857027512037556483222478783742904718403495290621072545753506724596566154263412292984384875683814455546803783298187257825962590714914001926379038457843393904279055758430791641528327703270998176521938434625043653849273451933142150882241860604180661724273644012661940776373395350845559904538347426526666149636427660117064622838746350234955655215561305027239405253894623790978613594847455032843214334192863518067427792117209263145719203022828469303646778962267044860978815275293745533389333016047587512681270849985759692849106435885424967704212943453917734918633447798293236373737317780036007604276519616573823844989995952686065015226873986178813723129320940493401003103388579813081077962404214629829969428788131083746336689914819103191282581899196369953768581544952201928509062516003641647126189617810699448380934217055964074787976382786623611940454151416966483389938800278548407209810952080795028514227101827101197224730097019881288681339683134900469930989421881820684721937810314994513017456725349175394447157821863235322712280642763986116750867870906632225983134466800761712530346121243854677505553045306376146193808482009614988716839762580655772351818193900438859982445242665671588226799671618161123083545634067085068691563567589650383054606411068032093766618582463398208346457467985172423996793279016448783212788677594761791190279193468269051926489572450777652360083737739354519628346194051000462332150519123459915846920298734262085709589304021468227152327899701973255949710226429894353451579993469339639223479461681637481485367835437935857647751603458157340812872479166323778267538905052211522926924549632309476329987420624469561491056807371711391638507716913650730992964207802652783374233659140690868259574736281250417250107621865248598784299863149044364755498202619841365900649581569463416987215033988990516441652080210679915654599803243409673116563859985285057638327205680579314301379619558867613453406231448026030647752662194322943531919991527608450054991107002939712735397133789417266805858422226993937646468752446809314600524544434160840977465422447152198063352328758479727130707359744381736613326095607717445010880199620417273659909182075066295511592941459002129687559394926907149182003686071510740407690595656080525885924049955121684411418210094492945011078985080006671990161579793296342098451170912896072877859020472638288120921569980096625070721451842121794730868838383267055576364280306786366223365573083082958062599306130727251514090690467089828060302656353982926425345690738098688704286249199767742751951275959376666429740385745072835615459676241203940384161827464114743826984720058845690220064045325300817959776991747092764856346334471316886646770704222997488038656142573302709349536852313111100521252937214795246142905435639941716286445404094497292776459985932635370411855143915192369500006263931646854206658895995324)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231612119777155819250993287139873038500453924709664433085071403736723301907646,3451289531047797240578108548801326714847161721478770371610543591439553,51428221535985526827247867037379213171084818523594801187568869,421299992220591012582299911818761997508593034481303159797009792231,421299990822793435769037545118543370700709575611738261015795514612,231612119345788444651939327698470223304708435763437103209333356260217561038070,3451289531248640012100788844267375306841414657593775933687687468727546,3451289524820274768001157533830104179360188693705542151434452813659389,3451289531248149562640051268134614103228650872756327155263250669944073,1897366485104032529754483602315405728849232044381211645022370792475646136308120929,1897366485104032529755287120395351463814843398721135205123021752558422194404244837,127330109407004544890923516643563267617359651085242106803087657894388026696948659554008547,3451289531047282307109139074592078875529980125337845364946863978888677,51428221535985526827269646438982703790822809858938279897775609,28272963881122455199235269840468769283414460542661198386145442624332807679]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21478186499706112892342281709742453888056161828850037594111600362597529447636205506862615844002441067487176244247038499203912718818895599384603468243060654033657205595568074543517553716714201598897995977748274356155268128380004421653001201608694520146558669740343388687800926761057377422406371366676818524354067025478457533898771595301894234062373077091404361704311942620593255529802746793329990717512780012590560153314519118529129666495787169064214037013891810098108039349560781610878950645582530443102249240277882310114066593758402696650928639424761723928911566198071455209422464262975147825430907267225676654579246514198882641358180957360226979339989997123892895109167943455549311666368177738221305711757997171930022449316586511027618534555890947756426190507477246319583872388452112058179479348001701840338169822609492962534279166666960697740685301127553971142691244641011809716064145310159379553171345001669045375235147248401857881841695212385074968078096747734496055428744333860621780541895147793913964112989394453946230466175283173647597918981037468309551659351351463201900533842234932227620919890465497994718957051180061865539884223729534833148314828105459695304396966999981098626068767696508111544666145754411267657010122476660750432883003212959302556989236766981237140924568399166736112242629550631164732886691833498908704042860745006895213476909404237169097951751356548291064752654595594131833136211837676374434353219576754090705942182758100757175902370652939297074914821573757129263596800437679625740585432493134476093800409331763445843204042512500545749935079205935664733043610024422188622716383049058758968434948630129008482740278364192021815473298149306847765994180791883601899615282943256680122270256017958055762499622430096047430016960366848263779227354535778404600603008686623298483806954312910340469756272527666428701051317747000486025099336810637347763959761909915542454184688629092271788093031163062619183348102549441355974901563102840980464179436871062655735030301677304367526949115683814556534023788213822773983958007571904694284580451416483238912045323949227845180036272477129296193617044766055322760063660367482433330535609498230869399991093462577742492827871763515605376561564772193826498088116177220953521227631087559073640230259553456338506962604196491536684685495724274866367575579752089761193602021444496742216603544079613116574751530473882578598687791066047871251009191626609617571529518059714568649728516063038143161158867136915066342317402363047798202325279895535187626576272454978775259319233971767060634642481917123159662467434602967833484470619704633701272824498284360321399987743256693658414213402210586494919957460086881498635147103930652910332579528353364885910047559900888118104572405105511929136412139075247473317104315056941608899128264630891354620615395701175504409957655252005)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [84415795488296262472185969732957814557,421299992220561077008924221194083981120847914754169001679303130913,766340219020616945755621237397226017901492564122844963,6277859085543754749064969444028736396084332370832079109924,6277859081159249837072260689417681897935483285476002414373,6277859087005256386395872362232421228800615399284104675110,6277859074216894019630049176758113016531089609028100964135,6277859074216894041409450780248732754522424963504075620136,6277859074216894019630049582535055689353456095079603552041,6277859074216894019630049176758103345124532691994703052586,6277859085543754749064969444028736397265068144120961613612,628634169118329482542102567966593376311969078258624930654513970990,187012236975533931773430257128114692530380608894502995414540629256181932057189225935224686,85080409535702694611776016856520376203,51428221631767594257621142780546225994806286418057049186680716,231612119345788443848421232780379905080004907284015654739569855054263455498126,6277859074216894041409450780248732755260438962586812596203,421299991582920203504355161586804207918106848439128993327492808684,3451289524820274768001157533830120795278182166870341476970274133295091,7725437396429746878586888781885041095373881373528327990476345476102225111323467843539196968764063757313490943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 545279031250015814641076564555629875051484208008022606095343796601591051896785975402964585275240191725879194544269804710902557220528771640127167147132018390888848680089278705961434582094515025429196894681921281970101668631948169261826570880457817499600442452139565391430532604749682405748579218570950268404170279411093842409275758143219442646151682547587228471691201409669876215096820725608203011100954023720214251211382209773059717758783608655243798581040536587817747578135151485528194545488174713931749223984575134174244678609687143623212755423320859031969600531506372273334401758450287199243556529305047618606244709215637956616127703649390540571757443741505629992117706053518550457229386927958709007531226652851857734317460202125751517373999161593807156982176116271672555442532675117693262317962688620921428934424969282784285321910646943390279308924682550574911266103230799629887582764078567955440944409023822085379870609287955275360012929120944424866704832223372081049642215199839988802994216121545684967633952900359287136753745567353006192353952451295692239295906251061269204168376996870135616096065982083550825881443038234366387632016289574124545403867791016038668382406304032165827321582644040587372731449614373689058778652387933098129705752350944470824366898591586860104458485168291771637369315100847010554557743613320509051471886553753474280692939577580488861241618831003016979551904967410446195919186137068551382933045961761566629482865447958721794590384479137180164438154577071406870894778676708654975829423606570996699440000634536985126499611580974521984999180036845810962230315451834650351843659842918312228763963041151928168736661846714903457069305385301463226460431192829212228594025117474206579985807873888675089355783990130056177503991036724338040437608521944132560951542671861539226802322689892082958610244890319598407144361490196155666110303859062408366558829339995879262086204188581024928979334441937501301732529584613838513036060294581527579476813246883236073030933753462570190207116106955180533582023627292819630931162892794233795087665608446187940607422792401488876185049625087236370623365372052789653280882022959894756884590221618699533400523371600185011901940546765391694906786075771953106119566951340813910218369912862794661101312309960169417790530150995916375866640413902183942230537750692261293553018642139884419340099653803596017642885677649402858596821557350188643845931860482030610458077271579455411565653208140251872667331329386208575521791439198554164816516078927375320298301722423335399984079920503713194117024717095775114986808301172406365397266477315631556865694488449108066507183352264050955804902313805258597703850205715759825970925004873927770256369525299345973922045138772950130981634961234631248331676241935040304825904919264794704839520727352814532783485852041850819950426349630061128168832820937722229124738148153057376760539313910688690713157259231272)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93547390017165154511184233080716066638365522837638]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 135 s24 16384 (Replay.Compact.unpack 135 16384 160037633454511926372310943872425888316371258569698904646166060192145622436304237303252122217820120995312644854702489616340854314638771405893968777119299654272591361277756854777586729904147582252354793951564960600503759949397296948282650198096785571494099436981882176693431260536533882755233701676022262376516623586056092305129865281126366146649401395348498452911079061196314325930168459802255049571606343727140374609751916916766848611097573786855488721472182505334997698900087845459311552266878315144618040491922735420508136505665207200913983965010382084592394336887140313396200246493307675199587355799760103730986335916164235216434771096406829769851695440726104509977341596912369966738405755102064371367755226230732474171097498852)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130266100391980719864471543690093437020389984562606849627701731278783063785472 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16518
  rw [show get s25 16518 = 130266100391980719864471543690093437020389984562606849627701731278783063785472 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (130266100391980719864471543690093437020389984562606849627701731278783063785472 : Nat).testBit i → i=45 ∨ i=53 ∨ i=113 ∨ i=121 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130266100391980719864471543690093437020389984562606849627701731278783063785472 : Nat) < 2^k := lt_of_lt_of_le (show (130266100391980719864471543690093437020389984562606849627701731278783063785472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130266100391980719864471543690093437020389984562606849627701731278783063785472 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=113 ∨ i.val=121 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
