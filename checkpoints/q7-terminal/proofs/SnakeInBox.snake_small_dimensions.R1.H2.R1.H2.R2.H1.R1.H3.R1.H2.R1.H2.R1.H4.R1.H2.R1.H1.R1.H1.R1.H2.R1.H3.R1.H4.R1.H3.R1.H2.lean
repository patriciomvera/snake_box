import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 20342374440963) (.fork (leaf 77524764762243) (leaf 81922811273347)))))) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 39033266823171) (.fork (leaf 39034206347267) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 79791760605864921497911300) (leaf 92919001325701)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059465) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46731190509587) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957683957892) (leaf 17044108140563)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 7896026202252887867526)))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 32437673631771) (leaf 32437539397651)))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 120407194820755) (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 122606352326799)) (.fork (leaf 105014031999119) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793625)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (leaf 53328528744465) (.fork (leaf 106113677910169) (leaf 106113677910161)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 23641983311875)))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 125905424130211)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 8412526040113556504708) (leaf 96218610196643))) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 8486322024707295297670)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (leaf 26941055131661) (.fork (leaf 26941055082509) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 105015105872015)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 106114751783081)) (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (.fork (leaf 63225878454323) (leaf 63225475784739)))))) (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 1515577) (.fork (leaf 66524279119897) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (leaf 1548349) (.fork (leaf 33539064504365) (leaf 33539064504349)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373)))) (.fork (.fork (leaf 9298010295745849426076) (leaf 1564735)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 106115691421881) (leaf 9445602264933327044768)))) (.fork (.fork (leaf 1613893) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 110514274869385)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132727140427) (leaf 59929625469003)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 52232104534087)) (.fork (leaf 62128917192721) (.fork (leaf 114912724066449) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 8855446076609906966672) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361344659) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9003002018649834291348)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 1777753)))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 52233044189259) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 53332555816989) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 51132995575837) (.fork (leaf 139103322218715) (leaf 139103053766869)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (leaf 9371950412022486253726)) (.fork (leaf 53332555800657) (.fork (leaf 70925010313305) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307766132933)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074085041038983332))) (.fork (leaf 61029942616135) (.fork (leaf 131407277777095) (leaf 128108608413863)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 59930565189677) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 139104127639781)) (.fork (leaf 139104396091621) (.fork (leaf 139104127590605) (leaf 8855504637150434525356)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856913457) (.fork (leaf 70926084186217) (leaf 70926084153393))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16846315747))) (.fork (leaf 16846315731) (.fork (leaf 16309313747) (leaf 16309182643)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 69827243696235) (leaf 69827243696187))) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))))) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (leaf 70926621089889) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3178761) (leaf 3227913)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326217) (leaf 3457297)) (.fork (leaf 3277079) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845))))) (.fork (.fork (.fork (leaf 3490079) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3506477) (leaf 3408175)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))) (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443))) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3391829)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3244383) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3539307) (.fork (leaf 3285391) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 67)))) (.fork (.fork (leaf 195) (.fork (leaf 10201653272) (leaf 12214255623))) (.fork (leaf 12214919222) (.fork (leaf 12214255627) (leaf 12214951990)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 102264245534736)))) (.fork (.fork (leaf 123154966773776) (leaf 85772107743256)) (.fork (leaf 100065759117336) (.fork (leaf 116558433779736) (leaf 86871887822876))))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (.fork (leaf 116558702215196) (leaf 123155772080156)))) (.fork (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 139648446742556))) (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 123155906297886)))))) (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (leaf 136351119769646) (leaf 102266795671606)) (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 125358553464916))) (.fork (leaf 136354475212896) (.fork (leaf 136354743648356) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 31 1 [30, 29, 27] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 63] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,39464374275,43759341572,39464439813,43759407110,43759800329,28589718409227,46181904453644,151735020720141,81369497767950,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,59379265671193,332092513292314,340888606314523,393665164447772,340889143185437,94567933251614,367281180872735,376077273894944,376077810765857,393671070552098,57720213541,62015180838,62015639593,57718050858,160547220000812,230921334984749,230917037920302,459649822396463,477242008440880,477244156055602,512428528144435,512430675628084,477242006474805,58794086456,63089053753,63089512506,204530908565565,239718501879870,459650896138303,486040249208896,521224621297729,459650894303298,521227842523204,208931102888007,490440443531336,477245765029961,490439906529354,208932176760907,486042931925068,490440980271181,552014705430606,244119770468431,525629111111760,512434432610385,525628574109778,543222907768915,525628572143700,543220758188117,244120844341334,525630184984663,521231599505496,552019000922201,525629646016602,33021399132,31409672285,31408623710,33021464671,31945494625,33020285026,33019236451,26577834084,22281818214,66311589991,67385331816,67385397355,66311000172,66310475885,67384741998,67384217711,60941766768,56645750897,302267762492004626020765810,274910391472243,266113223659636,266113222611061,274909315633270,257312834621559,257308539654264,556419732115577,547622564827258,547622564302971,556418657849468,556418657325181,538822176313470,279308438048895,266113761120384,266113760596097,279307900653698,279307900129411,560817778692228,547623101763717,547623101239430,560817241297031,560817240772744,279308974526601,279308972953738,270508584964235,270504289996940,560818852565133,556420268658830,556420268134543,560818315169936,560818314645649,379611858025047785011482771,36780085408,38390698146,40538181796,44833149094,129756600832175,116561923903664,116561923379377,391706724319651455163306162,33650536567599693697204,191337842970807,186939257491640,481643276636345,468448598134970,481642737668283,508035851194556,516831944216765,503637265715390,101210296512,110874169537,111947714756,111947911366,114094936264,473913975381508598435877068,494455678061052546466844878,24339961177119318538449310005235920,2535534551182010454857556201681,295012731600610359648587987,2139382855178826834701491671252,113021456597,116241895639,24989077512599129068293972283920603,85080409585215455019622469322819801314,85080409585223917500413821525277937897,113023684845,478750269027835068952154350,2535592580064181918814509732081,3773396000105323967912179667186,2198811231504886504404969623796,113022505205,2535609513438380717716632735990,37783417958417406103800,3783299521305122794240196153593,309520579395827449621614842,470287788290532664729211132,2535534551182010452662828404989,470277161668759962972721410,67797605706495997883648211980384342278,84567036168,233350873089307347243700490,105505788172,170161387157184808187556202357419348244,111948763414,4120019211105230444883934449945,37783526058004213338396,3773395998924588214412358717727,2535602259293131203978389131552,2535534548968130914852006564129,295012731672674566863458596,3723878399419406515654096589093,2535609513438380695726400180519,24339961177118580650671964993720616,1822452069906183584195434549545,3763492480381408740881655828778,309522645611314291016175917,309522645593277903078920496,23204007592449161808782309384982837,99062550838,24989077542822864908519858592583991,70456386216624323759461067773664432443,23041728506159402222755218484400444,111946928445,372358007887384040822149439,2535602259293131199580342620480,115170382145,3367340786149004507199608328514,3050356800613450082208637423940,30992789678531565930422283925426501,1938453072505124126963317885601132298506567,479958604479581744309408075,70457359891139638563532955323616923982,115168022863,696982703006230821012279327862065770959184,24339961175909507221069350174232913,116242682194,455246670926165,1938453072505124126963317885607733932200279,84567101785,461828407164757958756634974,1257893376615039338133994246499,114097164644,115168153957,3119720129029576518541408604519,4129879201086446822857483096425,3723878398533908688737902825835,3060299007143878265344639766895,84566511985,115169988978,3119749143249625618192473395572,379621450313938518376616309,23041728506161468258095874416710006,77103986340849304360926141043612717434,3367345621852282965716307153275,3109780340941191465814249509244,111947452797,3723985993964926174641589588350,114094018943,113020539264,5397335743342004957008384139956039195459457409,23041728506159402222755220095013250,34831632655246777520516,2535573237251068064956504904069,111949287814,189424401348636873194902144500269453711,680645824944624516937202231289189549871512,10304464406751048211630740917883291,32470161148251430588829,454574999821002989960434079,37487062844420294119840,295011108088938300936130977,26861378024972473799075,288967363785980987213877669,34240472037204135481770,470287197922664710911758764,459410703171527897864081838,2466254643221815541284275425711,2515763782460643926996114149809,2515784337298990773605037183410,2377097571032919193560605725107,2515783127635229232878178734516,2377133843235266642089476821429,301058983453612274676863414,308312538371300049725100471,278084522940498861035819448,170161387157173928150219485079993520569,2218641246004390518373517824442,2377115705658155233540646310331,2278072040624486938961631711676,170161387157173929478096828010929525181,2387030107042288224993598443968,2466254643222374051409743778242,188758245818256041771140290495912907204,30108185147923100733893,32174472685761461817798,33945288098829181194695,27451890065298370400712,34535655962384952005065,31584104809011551474122,31584104822205691007435,336094070185633119124132300,319167042423459685991584205,423142632894712303955415502,379621450313938522672107983,3723878398533908715125376586192,3723878398533908730530352501201,35049271596843900279592537636475346,10385831787687244639828752843968985,493256788495342665231176154,4278468280955347790035913347547,115168219612,113023029725,106577564126,484794307758040261008232928,109798789601,282920816586825333967884771,282920816586825330209788388,282920816586825338262852069,26861594224145819439593,26861305962983342150124,26861594193359493861871,2476148492572930182314990342640,2416739461273719756116578144753,155537688445777277236316439441303081463,2357271183311054189456251097593,5836443502015410021045828769230099213663235653033868857850,664272391165903886098524722651838063972860,2416739461273719753907621892607]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 219612087402530784834317164946085179382809066278683124885566170140382710150371997533239787216630340542675090732069759612387460180062816948563758108170146281035586566310591504508641293191352815315787174343554888963106972519961194037013260720568323253626430376696378157117899142790071315480880800453341689648010932980014446031523831876939438146173089874029453731460783430666806856613727717777717843366492929154925656884063464228215467009441217575630839776282191219134742818442452633139737113186954084845631896004781429520933530921488581054727413716006924891715952334737868823341985302662960896402662190911230639445866638547512424714360658475751562411487298436993634993934564707998368770119205914012927136177311303226305178732888254789395350217075322616673170641381154426196230434035677215099670310538607636596682261562701754545249109386796473418285555863268071910453521321102463031318271648610745267568987428351913879134161262485544340311051981100634120803775842441172567501174915555904817362228586515520680954450052957772349830420628280321921868074815446218204188795719230663655161534322593465085728030825063589943417645787231124227354656946634351206136370374566653319672833967191034058886800762819845381385156294083350554851873497878694513330462012431601336202549222710192037704940573615074646708590847794103572726544890480911049828678626577368913299485993444528905852202553649644646281289068063683632945657651840424418918750119516415225171851398489704378718520582902613076161003463139667971605524006313537054426752373483687215660959454167839864694664793001408611543321118165013520744678562529212911720046819793175000114309966690520740372728306446583298742837285332566875987207665930392294661656673527373476284303824146149360468905689253174492697709930874533369939154955968497276382306293528922697674064383263103428632816382935919502223920594041698226800801055788181809450299657895837034999993765528782121061431566616557796018948989271578017861743585142435545882757060003150750830484847979177780667280452375394975403101439242264888433141566786560966604609299557667114751883924446994246187641288573164839826116264494461329865416040216709314276765454785578569311741157091311453714772995584896520004688136309161921715276747143328249064323474251607662445543556696822009177253913403776203883314904758622164511024390709808533264051004472822215786204381496455236561182918675857551925910203350395404953172583838999658615024029880153327923063318126114190413368728814364492803162436903178465035613925727697807018310518515302998308457560911648147181498932314497939304859794575447038669186664104270659489370935588212782472838226071447777002732463770063583004384796040940835804586081708651575789553673820100730677808999714833660874331244453631089009468914287576052538022434384904134471726933484550092638017226137453562084093386479463953681569591097171139746547243378297571747071028979524944156834028486862543883329310937044354035553612773030079878852210056842733373511222788708078952822296352757733822503827161918441932174110676493133005775044054796506541076913216233483869301504556365395304461217429174064488171767579815600012756298480082961284478533950266336518160705812910868160296764837029800447914524465748275695304295515992726551966389103487166589716276008511370356109533868216675513457623427673836337698137271536947830995467930025527771326908403231796758509515800487206462474139748386191641001525862381984693375493428543280774484236783997467791404710361107423913677629105816032665926708954871482391367719741007321166839722173514986195862757851147831478107876559447306717384064725400095586174836453997179769836384367319192227653393616685220681262178810814049374877681164122734589933701214492072708884808320493848902179890756384479787941974546701345129781062733865395801299563305734107075035372288920749807518980613709743135383329375853019401064463141858149627241220496008939384801301633940287910482776940807367870892582110035794502854952372540134832342055622610210856501898364551838812300697914072257181028676304012372098231485650031149924598036159020002819000245774199512189183624220220554920266768987703114542907799274870107353162464288268169445400233070693752985337316520067247442881686729113376550668782988963856555887873008059725270130475053381378103327575011210158806399804238185673735012354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416739461273719729718365950469,94767059467,411048357058066173695496717,2535592580064181918812093321743,1257869190129599562512445379088,279811905220486822755186768686405521940,82955899416,27585225980556892053241344731943452,3109858921414632362678089486879,3050424501049698372588841570849,22717170333585195676965467746669090,2307797108824745428883355669033,4107742508908417578,1393956766192847479056300878470455351775794,275661947511497510402855475,295012731672674566862410295,29856974723800044570495395249558072,27156489905753658495550,14929656121781454110424799922885185,58490900147502390790198005455315538499,3050424501049752422387882267205,2278043023158189261682402890312,34093618750726335107661,3050424501049698372593137062482,170161387157165460946791412045652365911,3050424501049698372587767829080,73112570400034631188710815706995167839,1393956101173092447338212575680870850695779,222466703393909317098967656,2535609513438380730910772793972,24339485792427016597706669793251960,309521760167585557207356031,2377133843235320685285005267585,309513494747086293048267394,229723357652873638582653579,3050387024349290319090063020687,3050387024349290319090063151761,23041778062448813709110373809427091,20771653705702328481740258740474525,170161873984536519453487348185619436192,17363565088512509717354553282826920,27452033920970023080617,256318840042486368486101674,170161387176995477069626962895728022190,299840464462113288698368688,3723878398533872664338930373301,37783490022612004639416,3060342537476944929570284114617,33832128924828120125821589575045828,3644650234838800546445638767302,3208861485036234814373688152779,24339961177119318538453712347697869,2535609505025548419637296730830,3723878398533818590357076349648,1393966069733706768296149949383801063543511,2535534551182010439466004026073,3050430544645670673623737471713,309522645467177113512547051,302264220284781502705275628,372357417537512892522468077,233347625940143951204356848,2971186666095715317053902721777,169496610751428861677513005044418155250,170161873895369779399718856000079074035,3723878398533908750318340182773,23122858178429835316226752189698806,10304612958345950833597208045687543,23041778053986333224013949181924088,19797929666752245540180834546455289,10385792185695245956060604315505403,85080896363065285472934564519535350525,2139417916241367092773257384704,1383067065512405383348055494694317602837250,147561995675193789679855651365461627651,2535609513881102575485661975300,31584104815608889840389,204718312676495767022139097171845878537,631639182581701491216328069953291956654858,2515784337299044816800565629708,372367009952535204732900111,3783299521305050719057461842721,37340209683300512240419,455782891505944617787626277,1393966072005802158931327558647822144967466,20771653668227251621387605760480045,3763488851832612035582506210096,2535607095586705448671249863473,2228535090779487476296339297075,309522645737445878182712118,37488251812312496771896,2535609513438380717723344638778,37045314008291885617988,309522350535468914121020231,2535573237251068067155528160073,3723878398533872686337485443921,3050387024349236269293706842967,3119711666549271614484414108504,295010370147117773816501083,9220037974896929349874073808714305998452962096979770479452,17039163288443426628657347354156339031481193309,23204007592449162097017086804530014,28042221911050895463265,1257864358263297914518566245221,990970050079479301606182272353051282117478,3852689434724879246971749143399,3852689442399733719911641060200,4050759841010540090955609019241,18243686604871395363286530539244170796186407786,990972708859989429932058085208844562207595,990972709833663945243910389796644459844460,3922014087108256032145767338861,411048357058066157857313647,3367337155829698736953710187377,5174273821584839267129660755574919706605917064,220047818142338843678544778,664292329748109851069134687919590429299597,411052931922660649335395214,3367314185206000234111855006616,20771693319791555742423152992588697,64474454409112587928980013229250778012,2535607091896906265157354623901,11330107182075910308325424302375804209731408798,170161711725256063462791248699123766176,31879288760580645819298,1001912262243349517971947909054136426632102,28558900509164714169720502517011368,17526131376889907790096122354635689,2535609513438434760912161182634,40639936055696834225050449759787146183005301898003911302016709764237693870,156867727846897155285547733226444493748,3060342537476944861391972242357,162183666145628870042725544627421123512,17039163277808304429687718822376240671274505145,309521760077484979773543368,20771653705709708188312411418858441,461828407164722774384022474,309513495017302269079622603,454574852247034997724976076,3367308141019678125708656022477,1822467788303400159957789873102,170161874024156646520579490594992886735,1257893374253856096694876148688,10385792168770284481455795869619153,658861771611115532760543810088627452711890,93546855033419251531944579097586918700684316185555,93546141295216753347006291965445786055588045329364,2525696318617334709435624002519,170161387157184809810473359673501881307,30994037578915696630050186018558942,170161873865671311404612866411947824100,1393962082455575579548164716450531858125799,31288488529444641346537,28883300218163141336404689796862954,286550102550648480237818859,20122368935420379906938257668740078,2377097571032865150365077279727,85080409585223917352839868929964545009,309522645665322302977315827,64474454409112587928980013229250319348,3723878398533872721526152500214,14766604454508719723234773482738680,309522645665344290794279929,8207665252297519251226197271025555212749968378,10142205174656370341023099225150460,180784176036588914836150370941794522110,147561995675193789679855651367877547007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1057045794046507959425644242201325052289966551300533646231375302146728680732954283138278572614875825135551760828121254053979103349174691289035728869558284958190059473671129010303562475899279127780618791204792222125776406400108441831634045266382607047206797362060844117184576033046646620309125315724545208689772330140866450279836820817402959278110294290696424263005110285150089136444299470236378363865085287102954954848057573827888986193739060783807232693726076949826560419322676638297284159595563361816679224207612866730883780348149882389538364568036571624039258299431654420250846611710386944769937060221711199235611770511088359613140126568299843520310134786949510313530469872963426243174587293190836882370436449094939495998046008680059689886546185177053075544518311392489866763795449191191804462421273063923728495127612401151133686908017485928282405357274645212802069714166086135621273270624470126015396528602846365733047291274931744854457354395500106204243318538306196464238624448090807574693843164341829419775893479152106618355640746207196887405908412554883794091508510397285891782309813472784969772351101801879545189177946677862732540098653719462249196055133738173391714049774057844178504382829354097407015519034170062260679823012431853435363890236261341138341963486023784905074457973157203754755171016480529954185421234521265371528126407357057361176421162272847575570796466239751099126424537127591160649220257870200401579121075002604747563667889097135691439102831537738884375218931574553849931209362948941533218781196670800942203808121366682394406118350064798429924795646358145231280211185415572644457937669384066585448657454475897760072425420546854486524327484864072521273842752213582018096762847728312201145277451585763604073438443324724341638255366914308456333613405058307102922248863170790420101557009355019548503847271264379747416196039814877692154100539887353616965169215567709110361135294104065637739338618427323253328291831000091576171082458112379810237177957575233244628592369001359481213773593201692950720980863300118467594627757036233068951572505272060943598326440396679336505250994052983256132932667950619698677246181463107634408473651110921989675802975889960591409459022124963265798605601716312589174577442261173965002225368557358397151692921969323534171199798884761303624393176249811134617560716975831731930957038061869622240533108979136829871321362477849949240365010853903094530302376112556609921995392676237693010137345987874906268216869826625101219624996681094771870018865819692103252422164054479464310180222617048829495374967047308031377871164671586108699779248320582159477550885846979084777302967972587225392469259367099386902841427219781496240166166659879027917752431664242625361772698740459670774475484798493482135271532276974632216186546739538243952309360969442563273482020293203521794675273463008175632943767819888960650261479280852201491103801838297944118806950519840008501602752238122561849387421104916379402174480349968581831033693316394718265086807350326370549648639817335278931736886304432060836517704266771241548346591399015680223578857790939363794011840421347629181961038771913108642851590080503838572635951730757955120267056778209375666455108125088168293649255478951564963368652207172242759528383937707537464852525296941302638845281657931522918057207796531997868734307656379813708287035160549268135645647350321155388070745939111145322932387167623822581527264215492609536360498588374610954928422500642594251578358122841260370403555141163039370703999330947101994241941728140683988843266009593128208036334777281987709601119251692946678959939047394105216566465999376799527175187603279950255017499982900027833939553490838484385567235707126016380202422867410014560541290089490576700708834999194268801761826575390336010235112773801442183571946057962249443920484045435221689618718161972963835250820368236385678394482)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [147561995675193791893482961208871523329,2971186666981141018193452110851,3367308141019678094922330575876,1822459324789465032247671526413,24340010752750362258767647353639952,1633476333625770888197088149050193219818521,83085918475215905487503445102160286757,8117961310719571247410605040297265632922178600,1238062155109366094078000534571,85080896363065285325252525538802046008,3783299521305122776650426029194,188755243744327666796628100949362480371,6277679483434107957967763267299333259548787835216770536810,2535607093520453959427827045751,4558181610442855801,6277679483434107957967763267299333265452754745120358045145,2377115707429132736609310676442,270826244377184972400432603,469073844055673703655151068,23041778061239887655308564011521502,2971186667128732985183248455136,598938176717083698697919056325898242921954,1822467786679834455706181998055,4103816290599479792122311665905450514641458667,2535607091896960301766819190260,309518217960358054099686902,31584104822205691106807,1257893368645937763517066941944,18256298122621367925345027650786810,2535573241531253205581731501564,27585225986601521151314490605475325,2535609505025548417440689427966,421300393341951197271332105888764107657192824937884434260563498495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 81542511502772246402318878817958534961874221031534824264564661198840590494854431471874104497999315298394104488389824317398628920958793308690414744882218223411528532858680451140742506497470548796888451131310253008698017002483113739751210720895861568541947700654143483075556394897443562033201090204326137532173812885323796079295798977929501824748182394200948693054109173971687049512208805028258047600663476624240334104397780554467092741960438783395872200031287999293396943221877057539913363374394037361270969759479681288270374326561604379563475824298674004691739290836321204992822099730087235460300769681401704159624188383264088103337837243412476583110551240464574758637922450859120348345647010503043692908509902065877471879543387716838437181093446161638692251662821468218693285547119428946834532214924034173985612719841204201155553246374022997684224953327002234466894214955003402214314570044194678792715127514685811338460909139638736217142617449277582559573514453924845969154345690999595907916106407720712474365321518577497241200419918695959070406766018629140886786519488001692435306933909960955508244994885022418085094556053105683400467495698074825957979410508891797167476142743101370172304596355137312841486557492107416662123013572629901211416121888989248789838034168734298668766675509595003185130975293539514956459783273739701984348882030674767516802143892928416433681389961036263682392247132522099023160266665829559348894020353745641291157517527524031050463106838180191487327790113111890865063014976985581000159707325702459939276106914108715841097876667509362855418209448069026766156907331311611738556208355093108976320102519553841901649477412579883544961391333693959981303909183415911432127101960469785589517387570480551793682506869096399274611837679775592790762620224362252645378849971295935743999975759559834598982987981541128044896622079364166755761516633689029661355264234251233212650015435876091684610185239582211322199678906898624035167436450557366705694073496916347351929833898218361063415873348317017036596374051948312208285476714085666352769067052609784737899264603268430499854126747236159015323652962998475697047480522618572510542027315126334686966046602037960985098752284360577639745089026078037955094021020530812166286595658816089354805162604498956059412824441448998501158656298499257841219329368826687944579635263966607112559286452556981267458657732364284144821219130490434606262191403784862612575542804344596975289292385192539263892199278406794733436893506952001474656678938379229394988907588949075803813493628593099432187989011930019815875498271713064763637063509298187289019770435554259261915738999641155106939671221006601834297075378369174925864448998688781897535944553090899230302019562120796804618038972368148856556559531963041605056926573874147650097457459852426256691709102574007500649063092160120397911387906086871549101910610918257671303747207889608612853409992237232739931141505434757991515040358029008679462026280270114099751244062726548032333241471760855505624569611790002134312650083235745154017519385493855839733206792459580883921)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [275661653156333624854222339,34535655960183508997636,304677201370999989695059461,15659694097567212688447393966233119,3109777922941762106782305293856,14766644073426270429672445659190824,14766644087935446876937377002755625,478761485242702632563971626,990982679936127678104248101178871258846766,120967050036623537514271716094234465839,696962762638974773157689732799422651569717,380875690662092644266755418633728200726640317291071068035079004506730059830839,228514431905281406722807358,664272391165903889725302217531119676823105,379611415068972046080710224,10385792185696278973728732050396753,34156647478486546852598143961929298,10385851606819492837555239128569427,3050430545678850488929169839702,2535602251470738802859873703540,73112570400034631041100810131044079221,1257849847316485728441354589816,14929656102436279525083733486212739,3783299521305122719464814515845,70525661666468363728276729050879262823523074610825,70525661666468363728276726633027623594241102878347,64474454428924465145944010310200104589,33059375942923203679891,34535655960184314304148,19311171596153290128352622249678487,33945864616760112256666,6277679483434107957967763267299333259548733789820070663838,23041778044314926414897535674619553,272037975254912675455833764,34536232493508948858533,224887063754246604967319207,85080896392775852466333774888106890927,6896603640647778808313998771918515,301056917670477607735072477,307100070974981658363238111,32470161148235592406754,528174730519450320314204502567800831252196,143573987278232572819075323381236405996,27451565562001939142384,4787213231199713579520076787783419,500954137036049498683407419134532070315782,309513494909229073772877577,2535602254422109796852328765196,170161873994417072833907225196047832849,152879475803495308688580170672372389650,276875449691088621100898071,20528284579370858365524944420017948,631625222361430574600788342190643834656541,170161711725198035318705738069147588383,2535602254422271926438914103073,33059411727627567535907,26566248156187234834212,18760245347187278657285574060014356529429807033084186649021344948960386497446555031337,9991724854880873244793090530005944818949986093,170161711725236722273135036898442155823,154209109239487490662572052028611368752,1176157437789970536587089222273647555319602,1050914252794807602799982764078134829193015,286549955661304589926700856,2515783127635229232861804173113,2070082396070426659136667850554,2218641246004066175629141940027,1383063074258634702941525942546889283671869,2218655753851771314127620478782,2070082395627704801367638611775,12489854733686632744863739597915809468383663939,20771693327044077426245818732189560,170161874024156651538598299407867451263,20771693327044077390137832985270162,9220415132202023656340845277563918439563719213431206614932,6277865060527645150278200803788094263796765946656889149436,170161711527160275048301463436133079037,93547390327541225785480797438860161703596317677567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19601214285138071900309868903109414846229769721844319941888610907371853877317322916741996033589167488408297488220780562989090969558059841359021001779171379774396114466440816870363207498131955393456743724356684867869759334354685749632058485187778915689092294745854554782052180663233430406157318817050645813071352410319794008317078902661273665220029016561300864280090624966312719703704544718402749767455900398051832295692863650220193079822252133307172791094950547143443677739824437376781692443353748222388225520223178198262204771646460476461968404551241099512258033340019758197079088107533800214163278147955237806610070932916566305592538302067726979335824411637277721677641318623464779983668027962599460378150686372822909194528366162298927729754389585539044620465328419424998085209732821854678796903759864540911018658085761447331383252460779180221404800286675934445977175615149223783976933991346864882271301838648347440045144314698665530825511094919044420277402040225028410587490722392191653967821811335139810095129193961729022369398772759453502307444615101169435123991272991367605729010553963647117921554299855689167927438970213282448643269420940868840952418337911003951851579954877991612503016154645778184894890754147626671448121345048531014549523142050818268065567013383910822844918178025322538991353998515209839875371926243720446492635896714079619467899254600707447750421153485759573404510108919394994231257359747738774362698498310960034790554935824245184619269475661291563855397505377198077687760159566495120345346344210894425501542357751470953486497022746464214537208461374991539825912974174635414969348618126833516112146477133333381049671281337300099156497088724949719569739441246067273925238275083705476731714653953386319684282721997366076259883754219355088414483304824770556796122012876912000763125854467693748463759973421167005783478093691178248333567204977864021649644842769666683864341199603197432037082729106626134166548137461170519131923436268410009877280245082670387579341837249105240277602472634765774629271516150129325722775865981163890039067827608338800358952637560016588864265862724686608351508744451757439958649490805529554905353637679066076986497300700656302758298761210957596673543861089855744642855478081253046136793642403741867480984177298382734786569548717230047432973307531858203716977340983067676126300971398067799877743616648526373097482643097749718864754748075627692252944173988054779568819482611498681242024243468792079101678602717292809095882562408973219385960622475418391140381763601062105629118796531504076709588498957066497303876285211403694348341033817246643600371876476363072310644410255261831190728895634208280866066296218679420583538915197878201089320947599264686126759472178943680418112275841222273682753066924798893156919418110867876233788945418202410500202603414607635385162054921271987954853696967333995409431647006921765340470672789057019325566392221376434341998507112403188641899616575290689711360510592717590183374678220801428607385511558145037739078410421961656314379923749115678609153343622397663339979204598304089272785827304858454027145016015196494896552857649612441122965685710608148526265597039192390588589841146583312223999966146612981177467675257996091372950437229924478759668899974433511483331817282294277299716899361935834008600718584943665456636847421020090976772034905760761475494921920806756644310210)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535587749083810445501148436485,20771693325834560824352902768957448,1125538956567629840861676042130077068410710377582467082,84415795537790888402028072233670940921,1050912923079964647038234133810745689151778,6277775265867047539602906369391968542243836629205682395454,17282603823243938782465081954048376,6277679483434107957967763267269619071828425819336041994658,11062389311444367189618806520401676212875598264,51427240738839007193766204175429793477392587977435611055692276,299846663108712359662393845,92968469772812766859731241129780419944171856704844651933863233423751590808931946824071553995564521983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 665825932790637131178528549245576319181850683208388359305360449022612434464902029066655556986920743350138565012482001820583535384615085451672665507095197300291730555310668145949559548546800739332079375188819407594155528236168717599733563473788676044012217533792639257133451969071406895535013082200327469452280165110439681500087691442208896369754705970119465134524357913826783354846663049125413885356732328780279715706554963332572850847724132545310010087122291626424541234625508700661154885796069710998977775350035206858666382470791840660267864450759096869968373875424728076511006302715929386688489601198521402608045399484823650434089550417242784341748038541615530339956016108187854996905602749769119109244404857041493610355514080056631365234423342900281852699835780914660264823331443987363492933046572598208477442501777902624706528881460347825847142889404348639101250097650377127903952050117532968229824798667598221474586025785965957288269877017396396230304401450926297475878766367793086089805318401265766167469657174308582849208519939278685037128104652101762161605719155953032899453658633887912404333510450059407455496787191217721001737519962053767823109153353237930157335896602554762110862907938183661196839523323192070383111014110396021613605653811780017751312964848383695661791763635226199857881354979243791187733883625725596752001309894241009502542576767567341396091495875523021078649012264475641572354146704507349491437266185209055790350602829747964088097308119091378117676215654384483526174718863672820361408880423934665114333040972981348675494300816423192725786208045964396165432585783381025406960444673316648445231643497830868113857042044825610964242011104991754218460064058533474686012832805874731563305804359565084334998018634967013860777536456591345612659146410120425728007028840624664379626938644571955683572633110300490542727586147581911696955407203911648965179423822884796436678965538480768288631444084143136855165621461611838624290659020625104635537889351959387682700337774917778217444822959517707314416884158582338422681519213419627201598812043548426041845122753303745023685109599638826684008239178698546584101516343319486330889989246279153892204935854101952829728604626901217722668869865745483807053134512371594288507096047866763162857906038822100113679787796388143246224218778907513087091911032806106522838195072570423659526712799047291613338310134463634790736520207229520978208055840141196313004368991697464698302329707025385176870090290744802803394765253338375343018569383976463948634908051820866885583375016297187565749275186560894469665825967834961947165301159488276533395031547057737135911756109519587923459862848370741866414857525083498056877023977537140161343853979591797750081994746888401900305645355625087283089929869564449865677439613377208890431169724572463095796648994123029509574446839315309002757246920431165303256839366312567844400709360456649768019258107396948413646346)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6277679483434107957967763673046560540153254120160549575320,20771693325829838259683057922153120,233350873089573450533247657,51426750328292212391671916685472323230323898731114112425499315,516739857749186989449051995239693531026523952839784766911397403317,51426750328292212391671916685472323224279121914946800520567480,516739857749186989449051995239693530887809385707675195606230276798,3451190793743317433651825389464702225054439586966260346167414208895686,206902009128043930027351270911285230114155023097651481261598298669339767586576137687833303,23041659202071154730147572651268829,231612120100675179457643700279597149765695699733966007841497260459906082577121,421294165672380003042961614802997837087124863196612360541760822209,6277679483799617193551081784050008023382648193267522247656,10280659974206869160157244582524334270972779963097475182993595432509286675679133793214001054555130,231611678051909651522178307021884275448347283526076656909755238261445488450559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2453416730772022742892030117561800283434685165167289448550069447362312948982038009716778239598906929705725914463756779535388047136905801683774039034125567284988844459702611756144056575791116823768986137308577047267969705531868536959748283292166587070702671537775786717815644404366728328370221509824011246986050410865717978032550822220318455777929936222937789231727233324811655145134370564364619676917696888835090993295798085958282851869135302215740297987832262133622740240848429327383498126481422916953394132291630373637746324331202026310447254738645231320174135429054212216322156594663058148580021092944722701638179059316401715169026077206862998928952163095622105897789973781153521539160730983713830193385931321193898803620361746401760894327946648278235143770487378941339948828112865949411888179210694902582911111364540353266571532090409310204267016840726439230048698345337717231170476591772546922282811606167598364717089525815880344382867565282636509646522104965829670293154357906170730124383114049883209470487538878349725951057475844512974395943039343203123888726599684130855145930976864114960614302637667129006952630503580123828168403129722833318068983834847158756796623122646287544825642289418372671518828007842363975739586507903446558757131030545961881793986207148603338071643835831587597679894254773319189900514888800610340235935478673941091504589617533239969689239605063614075933729801140672899448257583458649765914175139944096541734511882541279995521185380750500513883368641649663071466584022530478019827524916390032777428532203011203771962207159197716645089720502250720688811148918689759619148917500897148518692262156267639326047056851149493500397181090392715111187691209152145034195866452902062706757351366069953935334738075531540960484308686014328025876764333188855680833206489514017569929941395434039308653220406619755614406733261931610379455424402400753203002395256845370976078708012196195377756683588315159778667032363951188072668276499933434755703448111766679358055697649730746117591519585939782541753728365212475904727055821403184259054995444053776713953774902443230774363530194781782085162957788683773966565580677908456686723322992687980182889808129849780330876922906052245386213232463426620435251097436815417967275910298502172315792445814660433376204399595208884569916901827036209329856532813568216283241354516276393070039856640639010630887615751534665189803858123333392830469533150045707484232761084210674991607575033341938171579047324381382231041628320731503402403421545780358372678710134088840687741781301921859755581468207858645374187303104556296669462896514287345212516966638339650274155883811396579705420638348964992306351770031100905172252161928921682318906163353741728388851504261104346270199904847600509639614552738452779829109028582910387747201707316583584675017867437195542974425120701430039715539589422031532292627059520085483844254601125013913293614904910514798188446855189292086488640231298720840465081224120681950487447415189295121088457880628181869590774328534335886110303959846416737175646389922732173877971011853)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93544713905961930125471402216994325907360911367248]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 81 s6 7168 (Replay.Compact.unpack 81 7168 37794940881455030614643831291200705170571926647034360913776906284819864726867957070695543272391795184049010330971155663764020961634273127837747387038465207802754515967585630471894853407560637647490198572977184650230540872432907904113976340948376269339706582118449886419500145452369318585216753592419669272278570955254295233570829067609460053450260156527060758605566399831375873632302051316365071824442125022024966830461220107928085658099744)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437015569137084532973403249072098308229781740197170624069632 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))) 7248
  rw [show get s7 7248 = 115792089237316195437015569137084532973403249072098308229781740197170624069632 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have bit7 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437015569137084532973403249072098308229781740197170624069632 : Nat).testBit i → i=45 ∨ i=53 ∨ i=54 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437015569137084532973403249072098308229781740197170624069632 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437015569137084532973403249072098308229781740197170624069632 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437015569137084532973403249072098308229781740197170624069632 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=54 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
