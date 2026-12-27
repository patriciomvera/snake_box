import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 7231862348606289805445)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 7526974222789667537028)))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992841)) (.fork (leaf 97317584773263) (leaf 97316510998665))) (.fork (.fork (leaf 97317584773257) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117110136283283)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 118208171548823))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 101715094462601))) (.fork (.fork (leaf 119307817394325) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)) (.fork (leaf 120407194820755) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043618171440365453450) (leaf 51131384569883)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122608365609119) (leaf 122608365592731)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 35736342732817) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229436549)) (.fork (leaf 1368103) (leaf 30239724199971)))) (.fork (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 127005338427555)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 92919941079177) (leaf 128104447402121))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58826892337187)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059)))))) (.fork (.fork (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 129204361715875) (leaf 6862972516324592599178)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884139) (.fork (leaf 97318390243469) (leaf 130304812916909)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 105015240155303))))) (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 105015240155279)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416622097)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318524493969)))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225878470707)))))) (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 103915996995733) (leaf 103916265447573))) (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 94300641405253634983526424) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 35738222010417)) (.fork (leaf 35738222010401) (leaf 70922862567481))) (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412670172895966150788)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 123709085556881))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 8043744303020015894674) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311307530389) (leaf 117112149942421)) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (.fork (leaf 52233044189259) (leaf 52232909840411)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 51132995575837))) (.fork (.fork (leaf 139103053766869) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 141302345441441))) (.fork (.fork (leaf 8302034753247350751392) (leaf 63229100073059)) (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 62129454227529))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 59930564976683)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590605) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192058031)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 1974385)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419347121)))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 64329148571733) (leaf 112434676557187076642734132))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 141303956300009) (leaf 141303956299993)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 141303956283625)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 141304224768237)) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358953199) (.fork (leaf 9408965512754617893054) (leaf 2105473)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926084087873))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304358969585) (leaf 141304358969569)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141303956250849) (leaf 9482770506746634698944))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178761) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3358995))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3375385)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3277083)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3162407))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3522863) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3178809))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3506491) (leaf 3350935)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3342675))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3424599)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539297) (leaf 3309923)) (.fork (leaf 3391845) (leaf 3539301))) (.fork (.fork (leaf 3539303) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (leaf 3342709))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))) (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14228185172)))))) (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755)))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 100066161770526)))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916)))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 102266258800686))))) (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 12482895930)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375)))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 23] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 40 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.bitC 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,151735020720145,46182978195474,151736094461971,81369497767956,327691245096982,433244361363479,327692318838808,362876690927641,433247582588954,59379265671197,59379802542110,332092513292319,340888606314528,464033908625442,340889143185443,464034445496356,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,393671070552106,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,57720410163,62015377460,62015639605,62013018166,178140481753144,230917039886393,160547220000826,230917037920315,459649822396476,477242008440893,477244156055615,512428528144448,512430675628097,477242006474818,512426378563651,28725121092,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,204530908565585,178141553659986,169343313154131,239718501879892,204529832726613,459650896138326,521224621297751,459650894303320,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,408630210234900743977504879,32174977212080062009456,208931102888049,208930563919986,490440443531379,477245765030004,490439904563317,543216462696566,208932176760951,208931637792888,490441517404281,486042933760122,486042931925115,490440978436220,481642737930365,552013629591678,427975384820241810414702719,34536448719079703908480,244119770468481,230925091967106,244119231500419,525629111111812,512434432610437,525628574109830,543222907768967,525628572143752,543220758188169,239722258862218,244120305373323,525630184984716,521231601340557,552018464051342,525629647851663,525629646016656,516831405510801,552017925083282,33021399188,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,26576785567,22281818272,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,257312835670194,556419732115635,547622564827316,547622564303029,547622563254454,556418657325239,556418656276664,538822176313529,538822175264954,538817880297659,279307900653756,279307900129469,279307899080894,261711418069183,261707123101888,560817778692289,547623101763778,547623101239491,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,556420268658891,556420268134604,560818315169997,560818314645710,379611858025047785011482832,25962752060549764298613802255945938,25962752060549764190503218990452948,35421892403824187412695,25962752079892577304352679485509857,27451673835331179581668,295005647204103767823323367,311907879299243541086212334,23909610725211147210991,2416152817,4026765555,6174249204,10469216501,36780085495,38390698233,40538181883,44833149181,3490025727,4026896641,7248122115,11543089413,37853958407,38390829321,41612054795,45907022093,129756600832270,129757137703183,120959970414864,120959969890577,129756063437074,129756062912787,398071264547092,398071264022805,33650680691584670011670,31289353326164871090455,33650680691583862575384,394124871286943072905269529,33945864629959086248218,191337842970907,200133935993116,186939257491741,472847183614238,481643276636447,468448598135072,472846644646177,235322603573538,508035851194659,516831944216868,503637265715493,508035312226598,516831405248807,25962752060549764262585005237047593,229719520423821942130184490,110874169643,86178107692,26714110299565811962158,37635807919851809476912,379619974628471217820340530,257527913381994995692802356,2079954478262363281442927644981,104431063350,111947714871,111947911480,102821105977,110876397882,20203726429766389912307142815322432,295012141304800008190693697,29856974723800339790458176694391106,2476177510334555939557612818755,494455678061052546466844997,2297839181240535331792960917830,23041778044314926414897535674814792,2367220645020199975997378335049,295012731600610359648588107,273243506387217992029409612,2060145022143449308805405741389,2139382855178826834701491671374,2436553755900015486631912182095,116243075412,301056917940763964056211798,2416744296976998214624686018904,3793203039553154290014651683161,36750364204313750999388,461828554846805749273661790,278084965896596592349352288,19797493857452180194914308276293986,19797493857452180284986300823703909,31288614639056880046439,84567363945,110874038634,301057360662582140735721836,26123706470962144219505,1709784646780773366659653855012440492937587,113021522292,2466273990020326973536880857462,110337495415,696979375635865440794415236090395668844921,478750269027835068952154490,3819501137640591740,113022505342,27747218134252147839360,2466236504464184582819367489922,470287788290532664729211268,70456873113303106294344707445323272584,36750364151517326021002,470277161668759962972721547,67797605706495997883648211980384342415,301058836672367999631790480,3070244840157428127491185906065,85080896402656397139494066357909393813,111948763542,301056475002715806500065688,37192671763905632932250,3783299521305122734857978089883,2139382855178826834700954407324,284130628156466261864092061,3525797111177821447951515521438,4169529558678970041954773569952,1881880445346907620353327534497,1733320387077744279796490441123,34536232493505190302117,3169281252668854067275066937766,1733320387077744297390018793895,304684728327017047777120681,307104350853677382243488171,25962752060549764298607202233389485,24339961175909654795021939850645935,25475914766626949163754738743677361,25151356598886822673028004585443762,29856974740725743986936144111047092,3793203039553154298817187156405,3109780340941191454815375233463,25151356598886822673028006196384184,1742383304118481565179821715909416628163011,30551159007139205976516,86177976773,2050233034920795848607724900807,301058836456188620449812937,70456386216624323759461067773664432589,23041728506159402222755218484400590,111946928591,86177124816,115170382291,94768239060,3179184777706134175467579642325,461828554846790351815905751,3050356800613450082208637424089,37931064005982096986586,30992789678531565876414272769593819,250273620774712451441103331,479948568225676996370371045,4288379048182891887777912721894,479958604479581744309408232,70457359891139638563532955323616924139,110873776620,1143519817813162639794622500962392465819649270565016053,2198831785457104699064819880440,696982703006230821012279327862065770959353,1709716200788819072073887194270859068346879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 735159138086548725863307245783971669671137272274588929335318431261300270115801866270935300971302818391439150760446335538675217724548211923691211496586152187376519055972589367690080729369385664963905589688714948266294019955214429948840014188040204092260266669416265463607445108904552884356122489759758923509251795725734149494598770572844956702907323970334775694020279212714319443857614717394384630648875649834200800988617191735996165211383294334320346736907263425064076643171508550163180737580985009218863930029808836191291875780615359558629328689224084875253395073471617308952104605395062251617727551366898104355568719387706650539256641071964448881485450404158799993789966233347170521712573835476083194480956303885766661925450325728418153059085013284633866256326874086353900693134594194580211498827594028877436786539717719255131442528873128881850300213954416643640528343645758522729818095031080496848446904065652473336708892677051650156366444063866530458025337499346326591358673650917273669803912063372522870322928925718220657470658334266671561885685641803021509601714174340915168049140296189905713490847760343168214386314752639278403176503634226274088572905390956715749475157514133077397424692334715250532174004521820838757387048014373497068866994805123607917171904020637939234282142533059289294473362037468625167374895426248944364592098609127745286442413807554203205027098997982005453241736909950532988274135478102439548499936655685762929243896985972884196329491053613899453094093549692672353929976838047645450023178303172150234636862276425284112197776571785502549068966712219408871120886242975292333860530729069875882100254623530238152331777961315247512429052061674436770443977072269125273272352313873836065854718394427742676816195800298402948673674251932157331454761167392381000639053020562054693637590192650197569134423345599863021244772881316778739352504018824827361269545456393675419836800723541790547537465584982045272571213396292037120853616359128311303785938833326351786418892323548229029489927994887142355075840554093150993482061311620565852749973585262539921876603375823073688997726116357364505958044364135306350839760435317063121725559570486044075957856674835783488831306331956154755453838222229773586364653816052079294242983421080803154150093532882636248256085549160220369166584978940860930931674878921177769391352699842726494611382733704919777846745366734818018928736702285750030699840020662573810513873942982258268008305879596032450595383767530877319662737880727585064892275107136471429870741797900296076279173934998890646291139484437856614823565612312316739339704000360746417232708652037476248041545023821489966490361627263767134919038324065084664761038394997561061684901188757357590967631923991006378028227841472032465195886691404260910906820452708312685860719318431847968502083966141222682874005750575363122961814131245783388596577654007092322229668860965013772432125398960443532363772260160451473202975527710482456234859831839526372780002654233247185862333066712754763600790093730847212654299205985118564382460908863929058595368094198816023290185237869273655092974684224614876208254280801215359591036393054956245102868887784488642578488217302520400895317208763438345025019666600779841448031919566867204716164689562789117257285431153548233132995205531092906123555311311913434720827380254967640285375103435781835869234877043341437467705306633663254216547038666572988171784423061079493635963202101814966356298783645847283053437261571930218915760411572728172147096110337839589717758609864111542747125559511081372820100877624360009599050450322793609290296971486673828285388884021010638628269045545690314480948673582980037384728057238754079397464780399580951656725217569061853026360835449869616725105270337676933931803194124448136043177054189891310202173007051580241757127220026608521124202495052611518082282859193884416358877943061974881238824527545037144512824056325426200634552433689530292770487545025562070296530535575078314403594295459156741646871392048356433829025724876205235301274167794777992201879337369692090122191054665117008500711739314710133286391852922783288717619614007046143044381243137616800976111991208409096792964075696886625484687589683898272395369514539478624290927730368974233930147363842543463482303426009108553138178)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301058836672297609680687617,4248764971648702732978275488258,114097164803,115168154116,3119720129029576518541408604678,195868859424670205243167242,227305210955793596409877003,276871759909884336914338317,250275096676392127540924945,25475914766626949163759140548284946,3783299521305122734856098255380,28558900509164714133691705498046998,3783299521305122776637540635161,3783299521305122741453168022042,227304030220057687430107675,25475914764209097614608468057952797,23041728506161468258095874416710174,3367345621852282965716307153439,253892933046530587658666959617190629926,102821302823,696979375635865440794415236090395400507945,2080014525801965732134944946546010033033777,2466271570988042082564615311923,31289353326164871647796,32027223089113253712437,22717170333585490824875045145940534,22717170344465971189690463112794679,111947452987,3179160593728676871368181158461,162184964378319173067663356096038965822,374776154674522877107835456,3109852885197285618142229107265,127895220370994013727906730510039206600894300590660,20852783334452464924625881526833737,30551213305450962227786,2545505773849958204037060923995,114094019185,4080405121582948001594859852402,113020539507,110873252468,3793203032468739777818263032464,16795637811361888502682838820459181,241814238730091270764696264,109799772873,94230516426,2080014525801965717620751525415156205392600,461828554846790343225610971,3793203032468739777816115024604,2416716485041508486718147039967,137589783731901662199349991453471183646,29856974723799011120428926998320065,24583548243775866126092999677252552,3070233959825105641224507954121,37930991930795873932266,769331913496675950318142937980292874180398118748460015,25151356598887265412911167240442864,22717170368644487167647482841928689,30551159264425464009714,4080405121582948001594859328499,1808420972461008675048256181095784609906776401239188230310077661320917478411539455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 179082647525256116026124752885373296146094622838716918486818828415295550666358649713353101236509103393804113875646018692733697655547231277998205173846898444852610583169834355403731802436499590629188620393032594572621547159370661577113379114448739534382732124934663654163287794136052227166876126362831802869198584264602820836702876504781638229121198914533223487878945030638370841943028256752654754472268513645340234512924270788408728313755849471998553680459042172490635791853775314922533002200806949535637065831291445419369743330006306164495883495654559317396750520770896516670208184532660823699072456278740013348266334626937172201747404933639784689276110020965003575683678405730005196184746991322830645610094500597412682457257508671630045065867500620234254044243180398179548601185921144799580252066982846556553321228215969775579053118753561397767744500603531821473052762483824713740953121885749663680620592705456913768618704802361063992667687935587283214326566340102889425915550326444969998083955231334480623552157455439117894594625889008546463458647405870302846575932026736466884377902103566354598557401560256901079770637312695815554307027828790308456758564100864646605333177096708230574232854032495031938938340179900022657052299447079255651813123402237646096679843635322948849975214772903079519145338129088015526245641712500257488102217893526576515349205234126785012344651896866955934515624848196680868828148569988242679727157182803133582427494435048864790319863197130306119483004684433839536485202368109162176935770341458553574336103451400355074295268310781588850186609991892738472277612457332568319809535276393639477651419949808306086163944462542073324744897662214810837227834049072245822372967514524678531453538912106076963872407677329442621389372451682315180991963177974941394397674592956397800984367569093703336197218425482571403789982525667502418007989351245744442637255719973661085029610124869138097942713827355215606900284262680743774981354950821544871509831233702102687002206644518519017303586819041753144800245358717513239458195005546409616309359427275654779711205157823930752812388248627687104043768000994739813913197236846265885778318306442811174471080185210738274376268097724836755382557189959243722429950851284575331734307726048710430114616854308095188843427091142180926404806229145322322110687865428558581348018472737710621198951950433167567534599806090518429597532516664485143046122426370003578766146236173448305929936766461777500259430561305979750885887039626523466158098413154780772253838626776785854739313590945535286300059138167764796428960712789634487906892467620918992085805902176590422217904997732604073578632825387046810463990799618322769907622095543118094827410945487095872419947645851381939971820942179754269564681694467611588348526058622673936241311882313288100842958633228932030553877000508032099798929855743797501744119654296625115522673691194692954081508512840234446756313196799875750496834218240879202942551239197642023798950591141483719480614235416251656034549726531387565468956458742141771317418)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295005647150034184015811652,93912587096762200966570182856855858065967523206221,3080149569840360739476367479886,85080896313544063617944993504364598352,3819512132756870225,34831632655246777521235,232516304018752999729116286999043977719260922347236913547185678979740596081751,111949288536,5542036717352771138978317059520384265530819623891921310819,3624823851101936661010415195236,297428516934256594264888422,301057360662648111433389159,3793201823100090208032274453609,489630011036498777707058283,3466348180898822679940456748141,3783299521305122770042350179438,70456386216624325530816945786311742578,696973397761173752458366480077895551161461,29856974723800339718409370964759680,379620269776376397172642945,304682955638110932312691844,304682956502826251099477125,85080896283817780883480220993607144587,116241962142,11463938875852390715367033895925375171812398247,23909826915584906826921,37487134778853996598445,2545476756236518946122540258483,33649779844097590301877,35420667275173707650231,26861378024972473799865,20284846164662158320711406885868732,23909718829193849738430,696982702356688631741398027796764844823744,37487062721259958670539,33059484033738884519118,257528946796050265823352023,23041728536384761322409794609124568,23909772878986988360926,32321614270791040505056,304676757531996599902180577,24339961183164980600127593654916322,696970071039894946381681397786508253992163,3109852876342722328979213030629,422945496753377312500795398000997380169285954067825122125917623709,37191554706249824998846,34240472037204135482816,102822352322,3793203037191682791817545258435,307094019379952799304160709,37486702611429177890247,470287197922664710911759817,3464771154908224265212558055393355754721214402928443630774315218015716,414717371365025654430657555359950548001878481449862759745433048557,14185987925249282124807559222305940481926304816961309003265618729816014163620595113277552204060159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8093603291442175985534999740604650149162777793197429683761490114397601457658117409609601783838685495614233954270501889643330695615177534442948722151250490974461153890521437161263845212781621160362523177901056938509363835923978026027720489082073830445372390852643251264286161040628223368512666307032239725113719828360267354857515580815924750802958631173604469748020472178943653732437710428663653990145184440439585217478711685989115887149381123271763373035456043453616105730806694092302510568230761569971825679938370525887838695971544800258467763188744848013939476535960712063793951100491209270886132746349878282326700901798939352893486570439797004978163534083556256494476801544484542486985620161418038074766357137264043635942375009908678885361785592905922038625345728339771362919166372996573097636688460008583559162760928064629316862751498303826525207778434301742800268986553614484402100878500203769298413057212082036742316198517425582178933568907525713736358766820024270211323993869406659964294829099845690526593095315873597669862328443601101932705660813831000268473474888134503046774863319376080281966976727520372639609593530701317493651093493064142418742781018371909158697002909870112797937955693420030081259689951180217182362761075829447842254612562016640424907478451760625605880440816735477606797360058241658229107296785390483842268439961440368170309981710636963380942392619088325544467320295408129477162368587376966515779444661184636371736570956849287076087604805496428765524280842250929784139586233888951489646145220647395004566927329334944073272992351788227323885834509736514362958111867796180494918825847895069855917359388550982341477665634635437836482504063882306473335630399333272024880469345328788565397119790388635275598543848792639968154861479439659822572844093071714953234618877223431545142434431226004610805250950578021527592893046021098105758983257671848740753727861755900600664931896158826723616781161937094784667357381043781100927081768544424878097488917977564480791739818547018581524264913707478178223794169276805967559014178399271937509925636594470053826292381785639104482789611491143057460652157710794619525534719658076107608282846444204535964224699195522022004771207986967105345776678585730412260484643578871907408675782875784952669699614577305643638538744669451906993034409043506286727222930014239830522702775629762585640420000696604190042011109945906339257853473300092739101508497082448719782444197433544312400558617133644109328319628809675022550061376808159535393829507368916776408773536083158002019488880338766426482483820722207076773710734967175549837525490138363806994140080886135180826476358743596684080874581203129845466125606387685914919199358398405028485224744674953255300874276440042697489102527187950408229914602660984188419395665714064463809816937327211040839961873216458184912209332646030476113300697698363973764826658614500570656923935428433339942720732678334089979660190345158965351640158995459887631767835272001218896726773325754713351502685831252454785281336382633988827660025268421128091616660)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51628990849489162106089064804470970024097701491988641742755368,10385851581424081578169382155884077,85080896402675740690495679971961869871,374785156793719442012575281,51628990822559898579669901479141894274191639025746571527362098,422945697620584963889937320549925064461143116999683306734010406452,422945697620587958872167620902730193362286560842661336653774100021,422945697620635855204718465956773885893711284986021136857457137206,422945697620635855204718259061106789447305110413801269402107024951,6302367049980142602908198381581911587711381477068559521336,51629137999012735035944972947736561707719606757097378518308409,51628990822558802810286496244204990667512065162377840336737850,422944693063630934002855709570820656446250888117770387061333726779,422944692671309085674659563480278540374392867175316543615047472700,51628990831543750125608420218449142060843705730621721795270205,422945697620587958872346146647699603033597717350276722535305221694,422944692818410696837807059625491211149869724048366956311512782399,422944693088177802881230967056109715952593186569462274804411176514,51628990822559899516333869583189845111065277463499981441635908,188758245818256041771140290495912908358,30108185147923100735047,32174472685761461818952,27451601799733551109705,34535655966782998517322,33945288098829181195851,27451890065298370401868,34535655962384952006221,31584104809011551475278,29517529023204852635215,29517817253581004346960,31584104822205691008593,33945288085635041662546,31436639013189729228371,406215605132538870822868564,355432160788891122726409813,360275537912893099765470806,340930363831959589640279639,442485446296811935570007640,442483380261475680100226649,336094069753274360757032538,336094070185633119124133467,319167042423477278177629788,319167042423459685991585373,355439244338615427194230366,355439244482730615270086239,423142632894712303955416672,423138205676134613663028833,285340291935918021595534948,2773092083064675681564833224293,493256788495342665231177318,493255017607924786206938728,488421675800973269150013033,4278463445251997265129083442794,4278468280955347790035913348715,4040786212740095646600059819628,4090253029095270880087980480110,4209078345839049337029869606512,4209143638755366494641562392178,115168220787,4248735956100614165207198209653,4169524719433412293938318612087,105504937592,475112864947218479671547514,475123491568991181428037244,106578024061,107654649471,484794307758040261008234113,484794898125908214825686659,489619974782594029768021637,109799249542,51628990834532885903344545441292765634245417176610170913855111,51628990834532885903344545441292765634244236584989453502551688,51628990834532885903344545441292765634242170549653198032770697,51628990834532885903344545441292765642708045487865164813211274,51628990834532885903344545441292765634240841321175400350848651,51628990834532885903344545441292765634243351141273915444074124,51628990834532885903344545441292765634243646289179094796899981,51628990834532885903344545441292765652379452044782198210860686,51628990834532885903344545441292765634240841321175400350717583,51628990834532885903344545441292765634240841573431958018365072,51628990834532885903344545441292765634240841321206189629806225,422945697620617888598377096226895744610221412779239341403577161364,422944692916493401320198516255070336075725159326774759205332588181,51628990834532885903344545441292765634240841321214985722828438,422944693063660868844766886896986059473950313665905715602149774999,422944692916493401320198516255070336075734830733331676238730499737,30255578934535570724506,34682797512225863112347,4863988760683452062,6302367029883870614294221972228777411174861132357312616097,6302367029883870614294220674134741229729552539784747849380,6302367029883870614294221972208955863436459672408830154407,1267804147680352996499180033706,2416677798529620899475105158828,35420883269812655396526,37487134778853997385392,37487135036140255418035,494465713594297782285440692,422944691886560608848267398322771256194095908752780149269692585656,24795342688717003560637,443690829170483356947781314,51628990822558802810286496244204990680813495805095734139590339,20852822940068880010145651639883466,422944692376977142319017632065426266356495077247648864557639571148,3819512132756707023,25962752096817538851023880478267088,2525695107773648276458404779729,1312287004127529658985087727291440072627923,34240472021809630516949,162184964378319165392880931968048699097,220051213280179667255105242,1742414542274605278140960888175974121739998,2525699944067294602927847085791,37192960029468036306657,3070293205454462146271476520674,167502525477800362327216208234809530085,232516635369934721390760437372156435288947666136855002040047903545876007524071,34683139858365310703337,2347406355559875410397355841258,3070244848421623515705372251884,2416739461273719753907621893873,37044413121220783445746,27156778182317086840564,2060145022143431263619228374773,154209028139565681923057529752102639351,1049896470536797712518548264699,162184639830051325739460439622682810111,28383337876451906590260065207464629858126991252855205058782565755102598912,422944691886560608848267387433735514724065077924792707055063308033,210375525889509088450844418,51629138004999776671676978340402941757227458754352208552040196,32764300128355721910022,26714110365535969744648,37635879973039207880458,2416739461273719729718365951755,2238410805652363463629657446156,14136016815658123966111096238951808495748538896338378545390378311246616372,268409573888093128766494517,51628990822562822698014492977271237613016456210726185354565431,220045750990096677353297720,85080896313483610685307660606423373649,411048357058066173695498072,504135645168392620147873630,388078766485388219376080735,2198811229143595156785464645477,229799665392811511791463607685192361340605778108342518609502456345464616392557,232516304018739833683519169626930740250209083999941718009787613337246984214498,3464762923366940093927746777493764341839403367655068800560122704074727,15603905024176264950035099062078522351378346217440254216696306023877239876688838301672,422944693235285394144416646660719942399856486054839349219876050931,1355847134209430247030705326712854569687029,1904773562521584117404668188505224150865186063574769276734516597119182887543805951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2623567273019527088466719047581291335549829085553918071588572610829341342512215009006005904961916991493237313834006036922067440686754433384885224373751255970604195896624381573404643083522374417000432652264747081225378067967260684506397625233815196909888594882084159965507087112179316412185894372936728522329554199360042627847630897069262742787480158644267933797547284151413627710875958659882504899623872632299452125530385738024412950510419621523110455965433642420966566891805513560663135989522854378779508829967435612031351507535178165814837447202805047910696842230553425706180357704149923814725855328050370338888195628937001207502205646531489232584042540232198958439372272780844134297990209246531450958025695408003615672813894161788697810156712358503103623961358854416745555076178445415489098886483044582938777689869291865710888714629534555496421196302327993862806662713480062979772048011961002688789453562666293509432032974224873347433529483232645365508067900115965331803480885124886530189477963270656972144935091742643538876663701620711050354563912010067818630225648731900069625871622619926920796712765268676011495309983388584580486535320885457392419218810244371839790524345849901046366036305994655518416970423953804506853815759855785832836055896261471867455333523316617787460813483452464910724758621794327025140897547168750931333111458161765301487775950121121411342264689335540950028990242548820567315237786221608648491745099504833724833729853649115976151858458547519597282827850851769105620143894074644948426497189193193906963337221613141007182979989735730092537546191896971799638073027085907436586558115092362179474781676237901704300074359941870303699209305875142652565803369688833249144204035172810351304412129103623369655461625130316887812219929966664227840973600918958833833023478676726110599588241191858719432494286429195992712746052466951987243209862355413569785156197465982211913038816827936058445059768032165762326237279411438896612760812806072817168664164420193332197874551926322278561223593433199188580898889840087053070189834622293454161704154645602302145635863544281627217080199088740184641834399275596669908543397062689929979331742117321141777737647778741311225516582980133624566765749803423696058410611748434991468240597940992192246761594290504883438598374557031387755795583713151128409020780248048933303110205435453333468112272332078229064610490517562431377986958538144190917198247417540380827777569367303021574733677363134036056397703228225528140575331029592565669381633482330336048276028430148542271206758191994470784682879770167345254013266563474407791719913828525692390054262027469712770111083289297958198686897459146606282373796077517835305973711893405879323463150063685799501616927620176797380623872815408712363015353689407629374990144565282445459645284517674305300135853927520438085327430528178283507177914338579030165371381582171587646551022441610337600180976782777743686858656942241490676608087927664402454419538183764716208840056203202357906871328769144129451939082937427670843286460254009726777708601534910635641746916644142705043487351427180998431174641904267149414188461264010014925527300551479378062835316042930487920281876431535478731304591762170255884287796232222575294768320603833800765551780526049102151632284238820807324851314469734779542057879147451988540607576423805380117362729307676407107794483636073918821458861808096399497606977874488067241670671362558681013949353007345600506752926981164109)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [23041778053986332737620788963055742,188758245818256039705104949839980042367,218840368692951995351570685,2545509405499051036976123713854,25714123077344884018755128325574090846115091934937963200387441,51628990846509525910611407599745756863332684677830679582382476,25232525848965277569521101042522510,34481096684523589997823514495850895,29856974723800044570495395517995408,27585225980556892053241344731945361,305890702469599640033040786,3109858921414632362678089488787,2337514919485481402737951381908,28383337883031514363438643582962771961140226466672610422585165477009332632,37045314008291889781146,28383337850123833673120768532985073932560781440999530257308700797056227739,36455018197933184129437,27451889966313866500511,34831632655242214119841,275662537915365662125955490,23041728512206245164304390127393190,25962752060549764262578405214034344,290168320341799025710209450,35420883505112438839726,290167582453918325531744687,25385314167316786223537,168822178809387606603971444087015479731,3464762920354127438331764510403747193439756350374250059866556140001716,14929656121781454110424799922887095,67797605706495997293460516603259197881,37192905966481298561467,2297859734160186512993977932220,232516304018736540866599281302471070552518939926492772258860607583566739446205,461828554846816746537982399,30992789678531565876414268742539712,28383337883031514363438643582962777408980923723004489562002316740975827393,2297896001934774965064701188546,2287990063768852693607158782403,34481304692310739782954165007096261,29856964820279730287453196325001671,301058541308287839143500233,422945697620587958872479951118890786772446931659912612704341105099,4143813095423580620,301057360770741099560049101,2080011867345974132072969990744461946952143,388084079850297963568536016,3464762926983458011689516018639498250593916186053596542839002497980886,422944692891970475126218498118332109912425669609701672013240637911,74445774203715787254945616538280204760,25475914804104092455817591959493083,51628990846509525910611407599745806380934256093041675547351516,34241282748907394603486,696982703330798934589699265315005591984607,374785156793719442013100513,85080895838114635599865756829499791843,33059303711606328695269,25962752096817538851015077942565351,301058836456188616423283176,577178715886279451109385750502753301633514,270830820106540948193810924,301056326780088714058275314,218841549482691489252514293,222469064847410705999337975,3119763660248158914107237439992,301058097721653175725038073,229723357652873638582655487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47700088932126536103179174403658337563956486720547412914704743858645935979785536053717996857601616513056228300258852033450041393698984562993398643477812155395101625895184810021686085661475647564860659167488510644814757795320428889918365090421159487684798247462967588230154778193742608804142748707489596200326885809190574780909855208536045395361099907039958227395753817051645270657526292917525656244868075335007445628360401261430398700811541886119944689894951589114428469533921684548710819258259603852397776064565609271049878764445501375463158830243237284701005647313165630534721263853626834619745627199202273593005578534648029718939139165025036031745546636818962329644323461299704030189556191164780552251835483855748064985957917623656994551094164617438321612884540212082659155117951351174388650407468276135536247197956458841087057907027484950550838780807460742019840734256365618316693350357431760373798224684317178192425858253601298604800784250883575145375000430552113707377156548770096379087413747487451724601994609771366709740715760720326835997595622789028404701480123803589572673784867913257383595171684064187857161107720617211637994852163842229431343310154881040008012903699953329823496325290371784717961475228772158313594598802902884314415497111254536062254375561946385833051088941934935811656244059853475892996048927308143877225420059544338515787400646598882455818170439675199301768150075225886823288218109985288227392656303159435647415245545375616911063878096336277106594779303424617035811870584579695270726178114363357187887652803449228796080806156858628898692661466806853641829968197927851069048379744025195310596931343392987769603990434079705855370497315768715196597640538060911321483089877153834200520698810840892855267667486424352944488515288438439355038310596018630822623802557320734286053821042058845147839410796983599449720926237975620512828886185328611854205337016634020383335034289623715310719556194441834308369369453995954817462942716584888825557525152391467187704201656727219927669325290408444312231860131005991941895171298872243182991626110631800611704745156370381265262369248518391272677953990577961199539312112431593453135652036561622876342543342102613054672211900793665964351166434304268758121572784721870177427761021048873078511010231280336549366863102786122583913168884288127792070489160665258687090567018658466481717796923512241566089161312806257701475156863226602280456808320260599072786144210069947086044001858463193104320114042522717334228924776000650037794116293257526745916369584840841135652192376858631080123690841735598370140229974524011218254127590299049973511556116888930004028806435382634933461629758382538485107252804393056309512189032860489056598655103978379518044724727303271178393546490806629229856048454267950208446895260987831893971219797164288355625424729306071375060375542108701108331029532637885524971929916600196993250061726265558376470398921656525413850977779272171323784967633100874318421670095867215675254117620795205813263621371777717459115197800143951401276435976843764450024)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32617194543530491058688,422945697620587958872167620902730193362284142843448154805748275713,25962752060549764298615998326020611,3070233959825051595825124317702,769331912559990203477186752790643367610527722175896097,422944691886560608848267332984569042256920180592756146669611817507,295005647150023188899535397,28383337896205996949264681308391162213952071519615525908178869871709166120,232516303749100867469886540030383926022101508564909615109235822485796918565418,301058097577487400984386092,25962742157029450015565003040397869,116986019511631773278714811225905175087,297428369414349415783275057,23041778062448813709110373809429042,28558890586300848794977315641629235,302264220284781517201021495,3464771155711938621336295380112549575038770714685294813425003869936187,25962742176372263129407868882033213,37487819466748268157503,212694653870081251430629978591428778560,37488107906035924113987,25680714304861597833797,51628990831538268513202970831396809872166807824640356155038279,422944692401553943117014541308602174345102313165959620815399852619,20852822964247396924877779189242446,3464762924773918137974949540574417232308806761600620695513725114686034,4486124022847380054,85080490189924980418096507144166087255,374785747035484401603123800,295005647204103770776640089,270826097397764715659139677,36749301299813494135391,257528356446190115056556640,67797524626382444011397843746247809634,3367337155682124784364033808996,310731423983107889223965285,3070196483124643542324197759591,478752777568851908727478900,206050948117094091949500404585345522297,3169263123504034417097611057787,1904773562742534361958395407197235229752511670891737652085758323566379190771948159,3464762920756131668611704564936738084467635065232640574248990914026115,10304058361208794047365393947499143,2060175245436675758910058470035,37192869922289237236380,33797822254624552360606,276871759909884328860097183,25962752021863400093087526690986656,422945697620635855204539853099518544462169197890161238622535064225,37191897052389272591014,227305210955813386277001895,5709682301696517132684382637595283649372756653,30698553024673011178159,26861720371111921392305,51628990831544115634822224135362431831268703194460829313309363,51628990708808668072298258420967880862712624020926892895804086,51628990831541923025619642806952492066583347413559674619730616,36750039923142027221692,422944691886560608848267332984568312040656847561205673572600552125,442483380261466868974721726,295004614078322860752018111,51628990873447924089894610188076164843731300039654912698522304,372357417537512892522470081,272040041236183747312163522,218841401908738899576101571,499298908349725261288807108,3109852876490368361153159928517,4209143639198070324804252408518,2971186667866548685143282326215,1109328479248702872074074790600,3464762924773918239752462508703300754422608421712068509650769029274313,2812711000024906160493820418762,10304553583165017636569135665093323,8600633083084024112648552952437452,23041778053986333224013949181926093,20608176124192823071773857920719567,9087618921352024811390322480585424,85080896363065285472934564519535352529,253907698650631607918955630976775789266,70456386216586847059251190246918003411,15612209517943605191394862202922440310777486036,128617809089700860333219428829049656055407378111193,1017711554404873293105251045721857102048736365873601242,3114369201039610083734848115489205759844034413277835565787,4961077789709088819756410569849516814822457746616255908024007530781404,37045548195469024041694,211586961295173613380836063,2297839181240535281210862246624,27452034081501942356706,15603942082167065805218454563403497269174195585208000724124618574425709755596626893540,232516304018739832879535211036041704273577194646546977231007503664841726270183,3464762923367455030389871381927466646603047461226439877530699736980203,27452034081501942356717,691534862065506381993547226121776928299827,28383337861639955118262965034948172580582861101115611822468674836656560993,281713808976379604833344355,2228560484568226127152182827889,232516303762580840803559951615319951185082419101533516949595271889165359160190,38169241705025311054130782945390270889496940698967106252970881,15603905006985284222725560912716691096191149238880077996583272018109583336033596906381,1842262738935684133750389152655,307104351141907758395202449,3109858921414614328486222699410,10304078168249422613473980783991701,10303978863749071702000592935499414811181521818,3464762923970351060078274242813425098989593683371956937875088701561758,308313128414886849001102239,28383337843541011974825788952186783258424559629506270751719533885262830497,27451853801176330836899,149553565999368174913347941166700075946,149555107502112133697378280161702845359,2080014525801965732132583763304575209905076,1904773560091562740351666174970219129533863545823299107784218956256691009836981175,3109858921414632362678088965048,76738991798911685016038167299531282260972196413661281750096833,575682484628999526802098811132029897973173767257364669465385760847056470391238655263298347795145401736145,316484793153530643934815935456224742624904544800301579918319911630856366308324826620857269295065550717497233357315063,82965778473082495454550204575923742891992062993091403226881023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 469769170834100204615969641610122332977005459784550168957545759547405656920391028952008281133610794490053469141862161952575236459764601818896267168958657877551834975017259380633068650071449391766628184773226568958731723080519537639839113838083240402872146704352012058651658369947556596713478966263564723234650081036589431125080469259536331296447140745969169200767075558885742475439126735500158966387057656179518118989361143242718075643404181939379713289692153350598705136627551447199568632482154931382663824045644385577513310199551753669644845559704142559567156079780544877770052030642661973771953744859691366391489029880139109699987383721233610217261645705442580989014650135735478627413203418460170107826441728383725302259843319625772629158084773661576883044993390084289740401711781186837813712244746153456275345063941569473501668154126201519481790199535121089027777722961230268065662810255435699510297867119383807015334798256979711594318122302601601570176135590249205137727675299635144488270950217425682398422581743731983205058061049190034160995643225362923301925275401308479503807032992963143609291082607706381023935459832808572818153664559940626628110392863175274038606263278194188747859411329123878640244825998548631119345888311310858428404248594581265718262604511165454865542890897301251167278629780474208488623546974791004901080803339597982217596935057100017855414644334863988023062848019832307319589284117760108249962066169816509785295938970730547331960678138823066782978223150042429572033623366607969912575468942641598458372718068219498405404720559742919694225465034105858161074336895434654798858814129981844131125247122684246963633434054369340195598623769637622906999378882662630584086854830185716803697077844699890065865273390614530728343590731439792240573965538849381136579849743491367665980754703632575689749911225302214811574639341617838514018177299361159523060395484523779997445821660563232388503658427080537630791175232540663893529374767383645411315441876748127448339736199914629300171730270825855897246492774304144064677033151881390085686720694430398513436796703097703954641587065769565173853450996217092842195994211023432154768849669574968157365471054818023763991736436123648915818380427399403834131472306759705825971222631950433505643494726724629784764918502159740853999961133346155952607389976441558548799872762416591199403753060716665001618355568196006004937749192769834635933141286236502620591404471589722975334282264387936991488356912831335181933691631541178375808866707397342785019440673535363946709645235460183573797808554659378302628847578557700587790262867707316370219242598919892289361608160630752232418854533733243960142571857001541869176029072135193674247662745588208594474573594866376782848521165085977538043969766598114352926759805630374255368469125592373296618611283982118390761262102704020394331498270589775872607514786536441881079906176283479790743348282130276890464388827051670628835634789705572425150123730792205630358911956778645514018770905028317189103766278528925919432884340881384962716225007578249678782858592033640465712651675257524580415336131911550490475232060951034308977605315618842907618247782220835875705535133109010383727766790449096679760541108655874800725761388619485960259260246963432150211009300253046278819677382812437237579219581286791707486489133465556375842)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [461847149182795861154798742,28383337843539404889643997645120122710329655565538266900539261441677368635,696982698705854903083654755735878830333353,3070244840157428127491186433454,2228535090779487476296339365295,422944692695736214819122514612602673464327503612409518851653115313,307094610036051128199585204,290169647480448267691400629,307094609207254655270034870,422945697620635855204852270427965069632560499295657027026493021623,10385851542738602978499239236574674,374784418923954293264588244,305894244640800547561446870,290169648056909019190173144,290167877313593128732335577,35420883443539787685342,1822460533715320677875035839967,374785747035486605189783009,461828554846755158048349667,28383337848475918561607615771585030258001544821227779466518734070686326246,2525695107773648283055474548199,3783299521305050719057461845481,960849276335010646989219394831348487276977704111644143,1842265156787323341012868406768,422944693063657877881889161994351719200382656171151368167938235889,3783298310312817347042902777331,232516303749102512974443867223102475216439880912491925144363231712399902809590,23041778062448813961316353404706295,379621450331966117467987448,276871169560024181851692537,305885389230764286928854523,3464762924773967288589236276907835750970916843814787182068728448589308,290169058301530614695239166,3179184777706134175465432161791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 32993516109423729604487421747573959729041032662236696983174220137172016746865492641250980033466931339433402014373800217649875883973467134095506232625547176056346060290790623742578181632791530982071864394301053985033030752816536954136355167783737425910236682622895328785005995752258641575855785093189454444140574323513013180580277470342713369214250699072048535212437822638061036991785615607120198992057277121106444143273960995249796192148257633749769399797244842195914836445925817650184763938860605520296569962813717223036509159417515557371417811272933178846010965506316003623249564315910899815439301230955849879687197045297670553159807627894471312162866518299768038924076350444774647491242688439608566609094050316777012845217110679800092324722999836077945368611357001077361677478616224511374085770674229953076075716974249230440274854180881055119173602283653331189544160413236406460161703187611679160897065482702272933743244848486491235107194206251455119631464769666928511946522177424245660399459378735488423525562427972150243196089367953571703448748172899755778282899703776817276825014825589949116818961562843584227781216412492274014838460382714170672771012592339576356734876349220881835746763386060172645261474409987702219099212177892437853741236331980859061079531076987851248437029576202929298829183231935891895616641281833420598455632703978048597390411578508366168289817065129252715531537055078577994445973194294119596231391334177215388933685937025531176184343213430518334687934264702214286256210322200790859024858374994029945882050654306966039617519776574383623694159824440438039598119587377527568746263473751183480499976455189157024681636592856790622870978196131079239614289449822456179721196810222538583753972208470801494889519439441747390950541717930532172772998343955590981095545469120718001745985814861995557584780117013358551580785808869338121202965310527762982960320344934098069923003620536685067045499158107494988222157926418204738138626328377357392858708537718895395983600601982994761197498590124622233677794325095250617910579109324896135956772907148634600186164408298273547375151835472523363663166669237623623461395385074763823179897402122192170329157494725211687724248658738852617691148035911035242170741299607580953533554855979294752793499490714595573364512207987335267939840081938345895209556486105606683033826195027644593370560271103103987176136392220455391895126867546690522730563413538546871231529083578844351128490697993340037654207057530918786796457556969516655032136600250854616918281772367113662703912610468558997976273839843285730952809252967395052279985056979980044912539862801407047471667200901504544441720601969015805347295067900158404415812599013382428793994575764419939055860755275978766291333962266935984089211933833225228652450528061618112366363956420936646942283342928534041355772962717917672898537173638021753849987801766264913727012365672038942188181673922991111604844232256007300275767877007369848704524161659158002922261583516686501288)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383337869867477806783294319599542510320295147885888551775907980159917568,37486918810581583502851,23041411559657060924858603296431621,19960089892662723320120210279308808,25475964284228668315058910382169846,423142632894712304760725259,3464762926782664366834417953401379880010693901285069774843845861613325,25962752060549764262578407898849038,85080896313483610685433767993596616465,232516303614274804855963628708824045275689640108528453009717437272898690522901,3793203037191682791815397777174,51628990816564453220298483863502856820596859892947987049914150,5709682299035464655925693369731698959655411495,10304424798714567805537474441617192,213351478877943934578174558548930469679,2525699947904541684425098731316,422945697620587958872479831335509622086265642308969421508126351157,94229995318,422944692793878787889388596426692705884151392390879001372177375083,276871169560024183193870188,93912587015090444897029109471417311282717490782084,162184639830051325739460424228714717061,8276074915343749957855447611547527,422944691886560608848267332984568555479098155728551179519156723592,307093872184388361979371403,1383067061293505664172038543856636641681294,29856974723800339718400581582725007,29856974723799454220641849069543313,3644650234838854613822638235539,3644650234838854561046080102293,10304583310648117730904779124875159,139579116047406914187329197901857014482057622167448,3109815400085126236027799642010,10304058361208794047365393947598747,37931064005960353718172,45749042318667342389150,232516303317705517686420003972908543572144508819912587043744313469154558680993,34683914569881133916066,3783299521305122741461758975908,3119762449255853519696972193701,8600633083084024112648552952602541,4209143639198070324807473799086,270822702007711306288635823,232516304045696487734764311167211761681132116106532990542434066807108787937201,3109849250008075445639591141298,2080014525801965701904715870424972638724021,1109328481019049873395005071289,696982703330798934589404045295049543491514,11330085368775503885155772556734366738201616315,232516303317705517686420003972908365144400196307115346455658766265539954352061,646734920017942783234975186999469435331652318931599790298747772862,640152901788657959066355310269240033311721375469065470845353336767,666480974705797255740834817190157641391445149319202748658931081152,651671433689906401361440094547141487252705312199186685553370111937,659898956476512431572214940459928239777618991527354584870113157058,640152901788657959066355310269240033717826161139751626509929848771,646734920017942783234975186999469435737757104602285945963324284868,653316938247227607403595063729698837351583262394134109752142208965,232516303317705517686420003972908543572139856359559094061487649111221188304838,28383337807337099326955566891224220128837368812747965740912701096565055431,3464762915934704507685005724026394058695809384889108379732091643797448,824300440224412052424041050538487478253943115347849222818054777674019000935724485997162154693050572611529,175073383121222028687073018902374506708166748693105378648705482456911791223260536973238218,232516303317705517686420003972908543637482046987779161978783457978750947499979,651671433689906401361440094547141487421050650136816950632457871308,169105504284304588981208431924612583013294131654474210372585498818185654101779939630129101,232516303317705517686420003972908365138959001993216978683798127711859975004110,1307904923996312721655858538166870512968125933221025348125717117016185228354011083012653129679,1099418907811491382031212060624,93912765731389551773830906780799427378295054704625,7871862932561252651377366466516692672673494992834257054872039090833109407341164814485706149421658935730053110,19797493857452180357076884233920508,1377587983657208896825268419837870019452927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2531160693971401924688369515774631956508293096675939566289494430796080655820254166795787318914662461936673826529360930613288619160849594618101464218161828360469134767661100641286349762647145958139656844809333335087672611697990748229837299110025231402115302935875783570750596581193237012344284648515820621064899578976000214839392920789308728469847130024627350146237292813052464012832979670729324544716391733833969776724709138157979430456237938039384222359168887590570396959052147071345077102121988224567975202301227807137990266359151069819231505470542182751810665714244465103858245827455448467327104916038896294225715376281672537467749405542762054253017008086345999031584111625051050608767800448106058285240882549114547129209109324051501771653978850342667720191086660898729837171565917895568107670345385578577221721475786778054334421964596367570403506577198957874053372629270622097547020641675439006223149578059438202237044255648194728872780124565646534124016562945896372667961220310141824746483454000600336386642390506066857158514833478988127007717692224961101111026538811688522081748740555345250023414143874620361489046778042230865858781360700867899616092056431143018808934518547580864574075306252970555447041561453912947816052482773471339311541002207033384891447666712815338434478124397602553982866499763917438293774641635824924382710986332533988867153419709483444156586017973030144463173105886676625213947846704950020580622863262143225082129249630010017818320972608650466699813088852858224177698607456973955406281048571879732633933457621934157459220382657016738347806630055604383625203028280845995678127648665639120798572626077082555003342993062595025082835157807011257991488668429106932942726470699833538177292155592413432450809007262377703759757899004202819958113171940841350749620615851369025996587767435535781542475759507509062458723149786505018027602314190986009503198894444918625636003735024561284284033484043041282290443838958230070796827854265558414275053617300116735164711916393840417905866679974337837713825135473963909054753832061983959819788605888053161023894136898548982309494474064539692597410177845481815562243198030343737541318218513928271071662923363652294721620945177086519723613578877358556151219992442502711645341976595064828517726039478161271870671352966473653237191018732725130328549186374933769453162451716315084482106221222694679835754417103506121532324585356600303395740963257917104318246696208640663742997820536590068533975012666288410372026398696260662528973092031376732270905168805107349646564403524258807801019915172776048595318821117855196418770796709808765631509124825805075689670958089108408743992303910974897141734445638274802552755803017330498231198454128617285964248493271868808146427184607138958710862808903574190402854286893003612555990260475890402329620027086482358654898276781803958724803613024838612596300876392072582216964240908288923391643722256196090860015367000412829539259359849406969005913369764200082727957732752872306103354934267099778972010979945716175146550945090987914372950023289503565063491886742938517452093912043289261764867972716037394)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [56377825827973983313927,12750606821807461105154290310870362436194786768070456093042107769148167017526929262449946230202385,290168910709783553533026323,218841106670827722264289301,411048357058066157857316889,3367337155829698736953710190619,227304768017763045266858021,2476177510334664025948669976614,3496097423040248503044232192039,1916702915783829464412121803398435084116010,27585225980556449277329382641672235,28558900526089675608296524681814063,461842574390338143584493616,5709682301696517112872505862614483629014392882,32765309057824266592308,85080895838113426231216180445368459324,1709784646780773366659653855012436197449792,2416686261453242209030447603788,5709682305685498907015402941806039553935417421,162181069680249471591675178198050218071,1328587322982882755148254603392077159800921,162183990386848896540987624657358168158,33059159596418252841098,1904773556778643600887152672555052832786112717418526444050685614348418923932885132,290169057761098659410780319,85080896402660023916952910240332816587,85080896283817785163665322033730822363,3464762924171144731877251207694045312164763125894878053682808569635038,2466273990020326920764349259999,28383337874803991478740925769447310017631049128425809421820102372091666659,1822460534305670535827316449508,664292329748109851069134687919590429303014,2466271563903627561579649999080,411052931922660649335398727,1822439979614915722181572043080,23041778044314926180703755565408585,6302379023333912089984649970136114742561211095993199534410,28383391821029617056666517465485380681762908204135965750204633159025205588,232516303749074538794367634136588137870111612001154454988447594263875750371677,3070215825937757376390993781091,26861594019615182004581,6239019592998017409381004660947817611130270235082823034358961614321001072173515593542349171532130707893854570,513810151120622790387409259,365111831775401148487541101,183031890547979134167161347263682859270481140117391137176842094931401343055726991511560559,274490611761449387114373338842778411379,169105504284304588981208431924612583043226051142277928297780809965381647342290523130110326,28383337807337099326955566891224165653081549167155949222182651154489549179,274490611761449387114373297056504291710,5709518932262241315602464264299583217519501696,51628990708808668072298267061193272094097337906402087695982977,2416677798529620899475105620355,232516303964788668329878264417930866247338146378792214094599157610272751788431,162180582872692704464125499089056637330,28383337807337099375998426490990738477018933727364787442563537578289439126,31436566948994058133913,1792741509553738363145053381022,2297839180797813474023931683231,232516303317705518088179109813100003375740263291921697155593473479012380484005,229721734285345357396648359,9024387426292149115675112204876121785485342576423749034409,28383337807337099326955573104613528999877334367853067749969527556138770858,28383337874803991478740925769447310017631049128423391422606920524065841580,28383337886331362593619658007768632359495895523793699214008649085998768560,422944692965455430742448183759218307294730283059154429635908772274,960893857844653296693993472433358480847120406506545593,308312833789489383155114427,4716004358291551517341099122792331490170161174534297037110551400824048635647194310976374996272768797775929855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 127373984914124717867416029954965409192546800735601829563521707211879476794038340475000171249446204433853840144716136026984751645455081463695320688565723515970218561738040483182286624030511345400266443200707807054519766461860450768330225067867299580911165978365515873637010730377007413678890490653295187392862401764739625544611906526687837747166862179390862317734648735448009719918951061079089973594076813220121087763042622965729137953534157927834773971290692754108875186791591838942770485237715149783461143082099480418394067838429557325236721880244866908376120708759745251345520482624920086985312910505332445697083968788700957811543151292475955244467825543704778767132672197341344884081544597009687891542873889940202467972229316805007045389986355135485404623230751766059364600113540018470481351179257991686993136350849463891414395710714953463082630305678418297054135815547853880825201992836894913422245799113563663739864692594580659281569313733446257245297503309596324635142286989919614387423472838979763136839316473032859001745529142614410368543476878644662407948040441524343178063532928649253613872309535212455032274900205559785434368826218427706281465835432618933209757483410356680523259803226980121503806620533428920248053343853143143887529389915414942678147320796515291654147429777134668575378628465122217660810717724361634094865901785585028304499179861487707713999248952454390799331971518396669542859054758633896436673880120285310517659897449515395506614074412145536826805900244050382176537126023400881150056118201746906316634369887491319873375932938526354362845238609642139707872801314449128804501875859955076521929537668664477642328977055407780749375767039337986341198362093813072527518436717843138916615799804723299827332266650827177894387042275054087731804432130428426224750676547886228593184904933528810669617606489914036278578308488132814685223910153979254436370005759539355707686633644219768274524267183786854136802597446209230653489457032039299420432148812853402261033794165643744413259920570519762652057090043956886035799988555417302447718200278847373159066022844039023269966835563739404305662922475219109925952945066914411663057975048384712612397673197807453442892750454979498689526729251019821019837026276139729049494576585792427645707522234817951254007315641150546808465873743473005720342886154314611890582478336757208058134154482248222689775606258256833690162873365230812625801059242479616680264585998218657714573234775194975940514917522431882611535168485096947629170353683455970416805438648571351365444783132076500017506716629754331650837048863436086643896283012345441929373812990987056241088140542629318864977856885880150487069915153846752534637187549700730824664541790331796917857370034249501981433883560338585008987846834338909562223762070172814336532778610721710912883086771664161342103901302975818605471942443712549986257770282197796572329659693456798245120818729177128026427642625910228822140976713480015440946809297822032900692918853309997076865018268363825080082054342732514063333488426677448928119944906516111657590747102727095244750707663620087602003141281443107637144169875311046614113736753321606052858235311343629503912)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904773562742372574300395802150693323142487907315612297479015224837672208975176248,304676020545159097721561847,1822452069758609631605758141179,653316938247227607403595063729698837351606234493662164303820759805,232516303317712100508142905697996661194662875520439674917509510828242527757058,3119763660248158949291610055427,2248670961509874850176664857702510758208268,307093872184388356607845134,422944692965566178952020207589650541053321137890520494761149637393,304676757531996599901659924,304676167740719142908240732,3464771154908248925835592037676089579139340321025663400916228315718493,51628990852498394244984115032814995518278661969005569897309032,19960307762851802840660115499066218,30992789678531565876379096182629227,2822658041669001642295201637228,270826833519922070271468399,422944691886560608848267349322110419578968051836015627947907916656,37487135018548069376882,307094609675629017053274996,22716853391916786698027702912459637,257528356446190115055903607,2248733440337309546491374829143192973845374,6302379023332529443782341071501339528028306897579828749185,6302379023334135097436635276367530099743937579608259339138,6302379023333599879551870541412133242505394018932115809155,6302379023333867488494252908889831671124665799270187574148,51628990840509696046327997275676577422726027220566212353106821,37339525052583531094918,27747164064665387049863,26714002272551601185672,295004613916182279050863497,1257880076069948437562737533834,3464762915934704507685006482496768676742838667950813754048717916119947,10385802025136883935279261779665804,33507134947786305012361049418703757,8276074915343749669611879468180366,85080895838114635157125884663571358607,253908023169185266345754480522927448976,696982702518977619131554366400334152901521,20642761753455150022120169912672434448403504689926971858138552366816826637953102193554,15603904977130648378467554693570992806183210932999102451703357022148943584820535108500,1556470559302668591937779578963667289550030022798382362633652563111035825280891460662876906389,51628990840523947605210509155270377771215108108222450763735959,153549960592523462425420697,422944691886560608848267409216459620266988195476928488758464914331,4090226434055945436083524838301,92968636646837255498483846499738359617147896216553790311493042109229213378973706986500830407547888543,307093872292432967836312480,1904773562521637976406298982507492025143132296864528306914828966415920521272009633,37192960029470453769123,15603904977130648378467554693497400092955357684682057221898404091979296747087552783268,85080896402679373814427116549086618534,15603904977130869288275487063458309581227481696199215219255408558957736714022538879915,232516303317708809499028263291028186833557660353784548601289093285167078745008,28883300218163141336404689796866993,2169089789344289188200529372082,1747775317402253431958577435562947950945203,220049294332229100688909237,2476177510334555939558418129846,308312391463996776758846391,2377064925607706072445066191801,270826244791447953365312443,6179767404154894112756129856474635301521759920858169811913,2377064922360935000284109251532,26860891458071700480973,286548627387671304760992718,1904773556778643600887152672546069347284589561118415188220020030633035729345913807,18421112516688894822164840085714179127134561233,16876698115462298981035733346952146,3109852884902137712962876285907,2248670961509864946656350574660313175958491,1747775317402243528438263152520750368695260,11330150728240578492131682288527008394004833251,769333742381100016673991948260054364680250082068308978,769333011496433323888383227445100384953098818735088627,9024387426292149115675112204876121785485072290073067561973,386674276401195037778547010281781932090834569543105450379115307236585776095372485323266568824720565837498734979785726,17842512714195812264079943448922718237176570879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6700803527659288630543061845972432980521458418158038807201506455162170426679730950193776503509572194800149774623356694303401962365481678152913268328792333264973168103384442590372206853583383827822564202364501100700866244536574224605851726492438112449328376848963374313193445762287891402708464126326275298724371279820263907177034364440136742948787719486398510186354298053981882576752942713982627085395570466600819342397269520445884487488821108719807106077765265938724274265768300077899460930522796848565802413897590409826316313441121346891612661923049180528244446525440402049024050298017958171078938722537106640173665349056370328403786304640557266382247400298403638768876354704470682357336264762945898918539819156249599648302497989784510625683743798068912402926820671410827071651585165526546635275985881404910342173990721798131531433549171254473929616031226135817409088468914930467426766351623943769426441738544620073602635253090090732431723315302198822163145248367645252828972241978694104482037229941402521766345895926241149737989502894431960743186551607381030047685811434501229547047557717074481909568756636509744565206985094144491114311453645983478705362232770495100497257649141898904371239106134467924236552070883491893489881736467941574371858056030193820894922446933731490819830650347237201063873023050098054352488949502900192469437271346414308803243989754213470862915393197415689036377002927323592156648198903917731101718897750152994717252647822335008463976879894457470303601661619757782286281870799995724048129588094968553022788539281931773907889735500451907277312416098227042738019003937698926502234568391842770050916632989763287736438285690108419331841217627039991926020173803979314251332622234756521015811828599879666948375244496800561931482036574949355440336285514230244041989652781254654686052930638959818963497001298422924284313555304693211594181122325260130137640835152123200866345776913423092793074527348877067584183143971926746037572663915202766163526627328925000196225282150020483733170573117176707438245347116181726252396196029475239042108374162477697539629144920653649704509991063871159894545768285958944061726332109244816574572085730191342567156820374399142366783057913932445491283036382568108541364510849307577744762315381821312602098418617746897294128798342376024127791407910344286148857985576679402426710771492869701356424890997485839940955516345946138818418962208413777739957144886949799734059850399293588979774663885284417111831081020547426153129613165778326695690178094505987052510541893020654018411938961746749862373715365987962095334636947377665721610499690901985584095987015520848563008971740537662471224988539215823998281008367644310060297273882642476109200754583482120908662187649966296368878129260752080491383096691802930454378307587604975087505059610732477915341943226719786911057051560880730186515579589278531061288881346571991080474686168967567556812380610396200682185309760349822751424338004154655959787226314849122759847868976347245695381996989802156631565648901729078165184339568586376117072959707518701597114196667774031393222498711876693000226760438)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302367043037652980993467268365216626430451731626357335125,696982702600533162113296851814684260574295,13784838501514102059247636847281736053083581603195894057074597158933125718272815717424069378974817,10705348698578886411995915312805562163590604003,51628990708808668072298265731965276309181465993441922897585535,37486918601672763352452,159522613688678429739258135161049982342,168827209659172840849584784583012853128,40642227855233428517224033598067167746074897699280147808276502259390391716,422944691886560608848267392876259543247511156798397148646905652696,1904778086533655260231467487090862919166123711827041998851897491466756973227058687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 854196161966790189135156957921345187458976138314118615566494584170546159697402630039509709326497505480284725123777031084418763045876018757570144999116045166735704850129693965218220793761612201065611917032053065187732696867933419162109916636622019621740264673220218447063422901350466410075049164231932515454896948802057477568218774301291261527661649760780967151732248099049262810487376806593543236156475992962133207269278913021703651282755507533651914136816466649597062929853108338392005546975210575399767416899964782436372426718440857746630091169041898446718341015030908700949098768180976194461953556720751078365683639954353337777598853704371517482559334664849994268245325932190393047926735769224990743327813304414881877184878170534929237072820617492230529201730250451644675468978456718503628357462390444818993328782486513762518718728154686955633877028367804484248417574326089071142762921637669440958581324773104525109553096608363654512427567548995042914966371903428490284053833628651795484865583966830531504150356259875864923854314634367032507407930331647692050534643430530542139722320664520300362105705774101255167683453145363133586805907712870353817951274733167402756935849479168828732278288598937669829104158526955416496809894964998070661790209713608339041340936411283672657524870881032855002609446802495222031359906191771440145858843142546501886558409267566072071517437422019528767454359869707060779720749088765247058955319422365615740643081142641966964285169681937677731561569405708452212137634730587088024034711728415663632038661424298514235234304468296790433206507873356309701536163224359139067022786785097388015999666336482805916434705481485070748297962128384439803854192489729884607947765547076964963327403718466963018772152251878158481481109900364316182601270813447393395860859628099350750354002598929578080065365555255254302738024868165207194783083684837461399103907189525613680841024770427992549482816069358362051933389244967354292196628929942734516622454319643563845185948505076943164993722442465924748526252878509026286340200063547829860794767479295769832730264723052963096387649822207230945997311048084400106670385528761750962591873515117618535176169337282511172105732769607011400575403791490201250878181141191077880946062580659111209323458357769119511059905701664746454801804910517292361736808109866987587963950430040912942285246169685684228274268090460304857963914142591712159437019346903374265355521168273659156081487710817022989355168623722830336303705799588646575929204642099554589087154553321122368759797821343470909199039464928403126767189186568643170373619828154066617620579545849198456793783163328363316389138695612403861542825581101039696273546043056575322052770341132268077020064604312172066359743072667627030024766221502142578197392588913815602390413302857469240)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1904773556778670567416039532877109751410269009451264979631682772206677638356313643,6302367029883870614294221891109042514078485321969610696282,28383337807337099326955566891224165667040552741102488291300801942095275612,3464762923970449178703909252009209029837974906583969358432081235846750,162184396035038551722666573627296851557,1904778086202250110896436811037543980834460841825477822878972256485392874793248360,422945697620635855204852063532297973186154324723437159571142911593,336095397918854265183118955,295005647204103772118820460,295005056854223827994551918,70455412472758985807693058785398695537,224887063646023873126508147,220046933004872477789660788,220049884628039459394692725,167502768866715606147261295601824966262,290167877674017455007475323,3070244840157410102094338926204,51628990840523215204104029246783513302501140663829319297967741,1372180684819442497272825006425504413001344,1822459324789465032247671531138,232516303978270287168010911507982878302017534143360039747039534220418357307014,232516303843470553832257712534647802866923368864740515631468513027844475889293,3464762925577558910353962159151444379821276303011775652063623882122900,26861197856780138096277,19797731541939723078021076520543894,257528946796050267701946008,1904773556778643600887152672546060942401191598574118153265646476098339209895618202,3464771154908248916855759041420855661061079732290051245421693041026718,257528356446190116398081697,256321348637542010306766498,290169057905317204532700836,232516304018674004863223225628829360713177520573568315899770659203465274631846,232516303749074538191716827682159076076623642402012047428456601839508759946919,33832019971591502374650311493592744,2416739461273719729719708133033,20447135084343908156484489158993585,8578353805171987105327200986086801039136103715830623038339344640095200182889149182196620886714092,25713779783379414482738527570843376565480000018803309091694328,92815345717157254203289247079994258229506331289345,15603904977130648378467554693570992806183701636518384777877400713244969570653476661018,28383337886322523379989368064755156194690601389763248893603047855241471916,11240931392630226583014617804532694479972214701,3464767863897957168193348931207207942870442801045211980358826492602289,28383337807337099375998426490946136983298477943332237363610135496657643450,6228618657594446029289611686328234645205036274224903137226,316485544742214539000880927987400046342119388799752117254850126304219174106201602039673402499064344540718738147387370,287726019326101178649231623323007624728000317531149234294038320420374333797163834374730328528986610117728531256056965307770349567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1106723827251384449932268693898709058354141226474212443237163200426387518302500340546170529679895198910686146054153580304643768715463057231600963974970416418518612179034515306575880346492143182330425425796500475482446618226065577489343413210043489795959813754592372449601969487365545545864830492728319117107489838870903167614600442571785238320758181681533504504494698639131486024219257796493461453988314403138660961798539684320320645589491993287876282930425666531754477312045427445068943984216189857234972465621903223983990653901380933601792175568070085768969231594915226620341261807978844723920095580855728689104699263092606147978074390098237587822521880656933579030927344401143223565979549685329779786000489096418987096403134626634972896709813131662678369447858913098879379804792926684478084128467769522321996759303169779788458200439094520528181233519408819604239646525211855953698301944308539436178808295068146449377002991216742983337822921084912772852521876380833835699465749329201698909489280511631390766223887032974560106519769287995004479902239549921208234514337895349468017478199176864610437090140175003853482416940982888919978271150677813886478579333271180096429958282547199303312062885329744162691774061439167860600650111327248095684162263063068421139252674471559033580566891555330069328092455549934967681160288052108352930745506488129429237833765126940375524340371653299815586098366737306303563646528708352412203224382915134021477712875497008921566390762948858148423443344500725632722218502236024997342987156031250974930853081750434516613747709026058110166681621100979968132182324651883514311899185020261340751127131321661071110724249292747942727193031684271635673585642192578063816725055614309088177294201468176114185287591469578598626659545323847112116621101871338427934389358333281519897760256262257713949115505239361852142565004060681489474641655088854352226123598669615470062234404441111552633353073346266848334872489882965915349150454853849313808037574400224965992313389214022598686666335955401996922673529425307645457796552214018854411972701832826301389554988136408468938694219829702853121499144580215867229053255556360985635639846421914899076035915362770437226333619578584835864900499212175570886402783839379347001292585184208693060595478639956075153196103241757659127459960335672663055782994065932098435095735629289842636876397999777339816577231300975457614977689978871247722568953125574523701092034159204216943336493582759586960848744830076046549726823768429243774652177916538980964430969321791424250930751714475984715282508990794968523184775858714983733469091473929181669018132042842571740114282583815777005947122829911503445575999125398185978194974633695398473512010232593482162224125859864670862056277904752030202155440410540935878166565069646221014552347213814335407506295364988799432999186123150375917383778600427665833442314199190907957020612506021224800506784866972688492614409482202791710579312195251251841478950168836652486524305700699112173581882511066928)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232516856225860607632442397081010601677612612862838165573394105618725633697812,8578353805171987342474827719176213154145780842204691234134648818318928710100627339210808651327576,17039478995369703277633757246130580112525830289,1904773556778643600887152672546060942401191598574118153265646476098339211774732638,10421352848180978212683164425129429771541945167166034192737,29856974723800339592255804840257900,3464771154908248895890152410868999454667346764316333787272402315422062,422944693063535144626935840614618275993021572029687806809850423729,3783299521305122776650426034640,310731276336919576571029969,232516303964754111528872903180993028554850983648386051113372295910426672015871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13848956343690845837264021450783776324875632869604744749316358115839828117392893152151204335294370292320208218419808199111063072487550534457508847193397829334155593105230908179064081247711864085241143536951129143137723857059794887578446265833316499990473842252351916493802376872501628028416473426061109929482331316811983083471749864785117501410511338622425387334862505939951907056545474560148455113733229881287068883735810539941463485915077138863026175534312981179935934929346931909671002130655440164769707655475595810189659378734065389252359722762341686801594575448820747222150281495459064649895454382893340506039484983772028351011728445993108337778449471278910490692905186370120777946518236270503782400218822631818233762064961721592945817446517051872630229776531684690421095220073893935220114375323305568843542132033288937527943320233366433652670958264793733423435679032655971558422935914315990141845881289671793791502796161898781868156975217626512078307361985943399495432032074806012178639417679979765335165062340401205005969359225940521108173602037244050130119053723330443892091371101173671750603331372660114139666179161496862584230274359181876661772736903223449292208997189448193634605063712668180133351436802337405959245210442196006676908066857268412045768856954013586604224664114786087623778070599355102024048773231667258312031047398113234450503614188432855252200208797157156034416803811805436578264249749142226279702192629013997595496848299080901033233152741097888139291863841182473783711576767388096796684523135648154468833112150379256742792214694330738475696083269250290682223565684192452621636148726658496143121321192211157267531286894903918589263753542724342408400413002617445611920262013151975643913576338560902509639130489411149813935658296506971870539455983410251629051490777217170055509887135336475726305315676771791256517132141417760722103415462860274848293761053642171865540574526394392106506695703575540715212973441601686072433524401092074390270111435121027872772112847188726941235808821167927769957270662930610932886886279237311837396909646607941787631882485636225049423886946963304362227613854144596572530873114550715946557903490636664680775220306757025025519746641535387690943200967517703526700917226958679357884466611563886744421943361411344927395973594710100610972271490523847625699751738431643953238134465690017466025325578855702531588804066806280508275059098192219674479119203764051729245217793952431150060034739305350029603711517685244734820617384450263603066581324198981818083237643936309890308952011424536273547018099851683240415384099513801576965367845865968635927310059863200212795953694138407736235207184628254616119891015064293079262537534348279000538978222892520288539291793686800206863307550742242296006643731994408258637)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33507798548936882687172607150041610,2080014525801965701908995551081076813113868,3138889131154653661585979077023686343558736944697031469612,3109852876342722333381017643572,304676020473101509591968310,2387028896198043255503705385531,6302367029883870614294220755264355462424578166323455896126,261154690966963866065611337,383170292175554483747653374970550822780598038802737749,3464762925576479904783858406314952916935119925000136711587206227995347,422944691886560608848267371098188060594656428076584409941039557344,23041778053987071111786897221495522,1682719543641858161529252544839138433522076831655299946677497626740539009139293117250039196393,25152703707364657795374641096370924,422944691886560608848267316651015267574702723373066247385625045741,167502525319324692124102191981284436720,379619974628471217819822833,212694654236540526576022376203923925746,29856974723799454148540266781780724,256315592190391944733567733,1219710258334838891068355997659837873007354,28558900509164714061609924083755772,2971186667128732985183248460542,2466271569954772120498770586367,422944691886560608848267311206495043971221268036962508504256391939,4103816290599479792122311665905450514641464075,31584104822205691112204,28383337873165919990701497092475114483664659611992470087529867149822569232,232516856225860607833309664586736549953784685385329983587181069716734025313043,1307904923996312721655858538166870713908959212315859641260581415897288883094292600511539653406,232516303654714724856689588400824567906219085469917331213993059852948515760933,6302367029883870614294221809949654852311440182993220447036,27585225986601521151314490605480765,5709518951538156872677786492638446969074658111,26043881735236867899202532417645378,5709682289066254707347074467598609004345862979,379621450331966111025310536,64472426158248702742460201314458151763,1307904923996312721655858538166870713908959197698702205837750926704775257714956190269873269603,2228535090779595582482363755365,51629088959148850213288923475248027124072628467904813103754086,232516303317705518088179109814196129614625482136463803197534301400469930421095,51628990708808668072298263073509284740558646005442431511604073,51628990708808668072298263073509284740558646005442431511604076,212686865177167964631703080961911335789,6302367029883870614294220755264355462424578137736153574254,769331912827620924596462464789858731045798273448389541,51629088959151407841154252555354883572529881963189210985704358,422945496753236632006761607190623596617480860043678810653921815464,47375814720003722128297,422944692990086112356022381369938015541748461636723706689303260074,51628990708808668072298263073996062535986846040144463260461995,304677644146914148392283052,30107896884559181425581,304684728561435147316407214,290170534095339424681733039,28383337879740505150704543896224487893096262745337322248931197531905239984,422944692989975359761677814825677751370919015071068837463798492081,422944691886560608848267414660977166374476168238788856716205140914,422944691886560608848267371102176312519190638884916826043472325555,422944693088055073280790062353669551706950328526019790308658555828,422944691886560608848267414664965905156069029201475787345235979189,422944692990104080057151727490414411643081875620167356723986607030,51629088959135331189339141432070904190155693214082826691849143,51629088959140081203464938057738805015076330769786877508496312,422944691886560608848267403773271220916637878987590560674061659065,51629088959153234718200916184002638178570777316963780901383098,422944692205337641742038079925302822852755866821529749873941719995,422944691886560608848267300310149927926314991198453131693328870332,51629088959151042465744919829625332651321702892434297002568637,232516303317705517686420003972909168058344946740139013405503191984908785560510,167502525477800362327216208232658152383,5500252064790617078720919345052300848751918573790947534165246791822272,5351972358121288559850250762073692880046914279466974385519176935451585,5244132571452686000671582701725614357352365701776812095594762494454722,5459812144789891119028918822421771402741462857157136675443591376448451,646734920017942783234975186999469435876376160248191288706813012932,640152901788657959066355310269240033856445216785656969253418576837,653316938247227607403595063729698837896307103710725608160207449030,422944693235285394144416646660719617752508701195923243387459644359,37192960029468032150472,37192905966481294404553,232516303317705517686420003972909168080125676679110258980162106643459283758026,232516303317705517686420003972909168080125676679001296078188600886684666997707,232516303317705517686420003972909168080133653020739680375171542167002683452364,307094609207254655270562765,232516303317705517686420003972909168080125677247037548224910917271432664361934,28383337892904541658326022528184159921905168020826657281982565783545228239,51628990708808668072298260414809805185220497266846249723538384,3464762926379948932901125796897480459216939420607876507269309068651473,1556470559302668591937779578963667289550030022798471592847670593570168891619700536954187590610,51629064439206677201291157769939718767241146344454915330321363,232516303856914324860319386860826868788535199289946003444752487697823808007124,653316938247227607403595063729698837896307106514936976330929089493,422945697620492164380546049941869261451701985853313358599142943702,232516303317705517686420003972909168080117700256281866071178617745873176013783,13784838501514102059247636847281736053083581624165519817123668830318964148627573180419831236799448,2495990595001978371716375030745,290166990302589734903622618,20447115340175244891023090726120411,1904773556778643600887152672546071905224687104373071645262957254138002866046938076,20852832786749903771721316409584613,170826406852645476482912981714031586287,16718876799853763862631130984076481589553975979620845109269437426646499806018695045493133536308360291768309740691560287784584399389404159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1950541498347663211761465581017525715672630369415198942738228464654950269483065200948802780021999365969609406858198346569253815114061218687901057691043965320275881147539138308708541181713816466739544835718770982493274606877786679752334100952692330430389983626859458237413868241033766528584124161251628840908384700131847968516113376516926208581029893770626941044366188513305510663870808274317560971542173035440041280918920718631621612721489491971434344963998443271845071685630820100757149193300252300985091873548307156024179833139429270906100977732357424950166071325061336732875345498760797882659444590876513187323227380472300465306723642062349370635262852760508526279270849478186310377696097812383501194616037552672976619126798492800935733891013226316929056027337283890365296290198015210330806993724862242981810591749047179581508750455141772049228993373933013439334336691454451975236023484661841895201842204201022489650201738916699581779619846206909973948129625339523521007162474450585574855878499374856286312327475671680384406870951894751321791036633289349957867661237251244358827185393549184291162098579231798130301855813715793849033919334075729716641952995496594224217776276469081720695747605044040407336099669776490650875100617039713555253054879778653240081750181184538542661517653157431765132484363116149044351830246445979357182284906174886722803043046683734404817992624959794633083899227623078118136296238905783881175954093153149074723256971071238128865249818235236954875302822522923966795420348590203103087295549221506358357600217931698227301221052934597209463205376263215491028119801407076881805034379741629372449091954997480434253238970285895481619717236635083303103478069553528671229575269250230442964427737801895915743964707569582981772032469569230831085226747306902086852905166329651530659211381867378477377352657825929312845751309083502740653799977110460602223582336872078476563269003126911437036356870963976345230818717571518279188267470183689925589452238466223595131954074429173337630963032403568325313879055123905747966559177566124489550455998283951256960922029909461863905021406998181654740774849384602295245638081573603332743865486611108643270302678185497903664406730233680167456219211806113654699570455871427256278140314392865535253217756324184152046829945539900198812354678418924791689598013763984809465938765300321933779748057670946418243012064325484220282865639182113446038749944984488638333937281294878483169344604805766091860090063303183540328431109233774867076178686347543383402777675195908492541357408716540277303934224606121078550909070320737036226900610722592307230640666590992581337796460927969483463412647950061808699596335044862842951137531638924091389646358397434997647831005566507687310211725565645438312262809495075765159303222711061159056692942797804240899316930779576900515169569169567482494663184233912654095184976520346805374953473352026030158501849791894295821762390374540571284909953388567537338778221550221572762750526474444885913924541980076215478203415810135311821672621334095872995027549985053994867316034887082869070598933064697158015445056150574437011397546813982266512810114568860455308498115033819932640279373114593510766603655118474791350030718029743303510921337778360462963807989634497349639342283832201788481453230485095012939467176)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [769331912827620924596462464789858731298054831116037238,5709518945554764682175115186762483932917804165,2466273990020272877568820817033,696969406425897053925368457537443566365835,422945697620492164380546049935887492081754620605201141659889216694,51629113479063984909734625236314391123261062085595841145253063,28383337807337099326955566891224263678997185821935037603958996134927674568,671417488377760873867299724737829693451161935277107173375725186249,653316938247227607403595063729698837896351840755137794878890486986,659898956476512431572214940459928239916282784217672114332284923086,651671433689906401361440094547141487391373941183150541484984282319,659898956476512431572214940459928239916287620511318440801727327440,646734920017942783234975186999469435876425733586249801894938455250,28383337807337099326955566891224263681655966371672609033625562208280915155,28383337807337099326955566891224263681655966262709707060119805433664154836,28383337807337099326955566891224263681656940066008261469327329220168166613,651671433689906401361440094547141487421101425021240765057795534038,28383337807337099326955566891224263681653937962328220007379157515793509591,15603904977130648378467554693570992808741552547413735283565072144851907205136116526296,232516303317705517686420003972909168118247937545540972322138336658173914426585,159656362792518642780256169209823085193964747686381049133090826278438928313385596847172827,159656362792518642780256169209823085193964747686092455787625923809016845853995104572419293,34156746505225290970786595963874526,304676167236186241732947167,159656362792518642780256169209823085193964747686353815908939431187025498796629105966886112,85080895838114635157125880259350736098,696982702843813119293798148591810379394275,51629113479063984909734625236314123725794133517569949323504871,23041896886558697577210145881337067,703364615022902255043351505578718958484218138760861288776932743299940077734163024577920994271261801491695,577623728610452129464466481332060714667145990935993121164854471920,208713946784002256839533280177427557618,28383337807337099326955566891224263678997185821935038489510820058571386100,5338492384787713239952917254530183064710204673786225825165593356971255,3109834742898240070094595468537,3169280048465509030704834194732,3070233960267827496788071066968,1257883702847407281449993219421,10304424798714567733427097402387811,6302367037191646431669855595550477295565031422626475453798,422945697718742504562687040604929699871713662713101138860947975560,118124522981645687676893469768059021876498234172007575684615120116575981197036439473143306057708350864,51629113479063984909734625236314123725794134148128875689717138,127827189809801898470338062785236858015189088722891788060135273313518623299279712011726254,28383405307592200572877956966996935484781258253071284485767550049085992378,46824911987782092590423666519929408010536773879357996870677654563179113925,37488323995253813915079,603951801527591426138945988252978322746874601079776725447874620872,33059411797997385592265,270824178864266266725854667,205410100542219013858551336039933890810800394489172356772155472014225953192003075721407948,422944693235321312008655690930837878288823083647559955021948693997,3783299521305050683868794793454,3464762924371913907695009575249846998623153336857422109327458692935151,310730685897136973817327089,51629064439206677201291157769452940971812946309752883581464050,754357002568148968510988219246555726124703988751183354,1904773562190219393165835451206540615396047956314313584134197141593588442850045439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10332700612476834773335043444400447621961737217665450190692851193508681199974976650707520715651633610815954213069137538980655374901884542352855579965928063486531297917559748693566011715453805658181992350907792012074845121138242587290120661196710439095254989449723115768106851642368672287750334580262425448139340031489127786639585368010491562826965011479142307861201469394783031609358406201267770867572081849805349997369488804345723522528088488510257433567255937332713843589029126969951114377949616471584960707564851353855399845290782718602230543109340887023293948749309949288575865220219656949352632373528937416133902379213065312791845239562238261744388942479087375226104687464435936821822675007142875813255630741755504745897351353770627654980283042075719807843982102844630685779716528227734711568970507181954813944970125772466520558713757864631665234984002928980285249589336787753078342365472288208699902306760941548633512211088005043496513496778985057956878886210390828854708524769850310398914772558949129572377710491603991743176894067295527680247354720937091795383023847075723735502857884825323443370363408080128458860513339796024675055418213810056576663803791490946569622936912189341848660087982892483391428785253272623754942845073031018340427523880578720908057791012518125300007755349792720327399569576058848006013845886469691957696232186149893968262732932360597437213804621105300477824442018483212123622699821037172680995507092600222752874478962623879385319024417957450836982102647719254633537449458835030465386095043594015710676583564810165354082983181961107010032960389759975341248841130498303543374213928971757005703837314476514534412983153027168325208303820140574011990520444868902765978739940192343821979638250468492069563694276980922407430741850280778069691020765942087553948085403739386512034371103474715128094859698041371505692560970614413778965203666471607531515440889540367699636742843108471080538831104135060203763926682399494225785685682271684675128401554195826518426463255419852690845716537840034549130112910613258660541018111960499058554501042621162718076286905313462770607598087175500192811430183086305620714239426663380169429239385347311217409339496779262171681430463489967346849852166080014400997103634221966177999073203378602435430891005617171621260313120170977935721952782412545635860950958875967012208260315655737259659954027828467181717398933274848600965627996111268198967134331326352315042853193616976652858785331794629919631588953038074884258145548417472782097680783670366408661981891622768396204703578500868260619650311995472682053957793917418840811382704516133592888192768500605061690480434394652221194241167858463796771710306166632933257878342116437898525776989922772058991972666458042156527853443185412574953502347285426615289908733350464104897038622894685036815977202307314535698001969255550679207815005310290225955422180045550308436701725505131230810391489781111879093757442457304335945802069961434054469306334585788843102868284493175158873423044288182072715662213793872886906960289580189687798453319993450987205070377)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51628990855475472812596443158244539672382258523364844066745873,422944691886566596620520182644684171832850774714883200647462563349,302267762221753456221335062,301058836402119036642307607,4090307440055771812398194142745,1257864355311836881521593855515,85080896313541645765783302704748047900,85079273245348761317871070309357366813,696962762638935165121800108964654170943006,15603904977130648378467554693595512737395406731011914797333460556769543810979283775009,1682719543641858161529252544834196295542429397481142555801229105263540591710434032808462790178,291380788206617160766238243,84415065212564653396971846764115832366,1904773556778643600887152672546071904733961799706966843580365576042244100714311226,10304583255039596334212659381972595,13381971624003563297959823989270695592199368312,85080896313528341826275293399736102568,1904773556778643600887152672555052833098246925616833001147866951436738634605047501,301058541290275639657803471,1257864355311818869322107760348,51628990708808668072298258420967811517518685754701148916199200,14929656102436279525083733486219043,127827189572654271516406208049733573089210798468413298174911450645818566822914360206995256,3783299521305122719464814522170,85080896194686101006411829217623584573,64474454428924465145944010310200110911,85080896402656397139494066352808701761,422944691886560608848267371102175744512696205493158099018119556930,422944692401497071703801094773047443509540477876762249313370681158,51628990822558802810286496244204990667510589350794349534687049,298638475717465376837381966,304684728399063642671591247,159656362792518642780256169210426373509583249307065970504337295242850911237717386746179432,1222349412990264306032583819253676027504082027066381985710424122492740313612646698187777552237,23041728536385499426359923345764206,6302367049980142602908198381581911586235569893577757470607,422944693235273421523003631904012881869974943339474001405959647120,15603904977130648378467555296883849312004209867753460822425993506037000783286563155886,159656362792518642780256169209823085184983819812657859117882660510869759457340146328711108,1556423313109120024180608912152814849557238357804917798728117265072912812795373162420157460427,15603904977130648378467555296883849312004209867753460822426001968960513997650460061684,29856974723800044570508589658255349,3853587668744200846548174185750881361564726138629417418522013205174701395537473752419863110237912968432568492762300592127]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 72347813048370804064363717860627516469331344796527381564434319537621873509873378604110233734995109708170273624726594149362322955810824505944574068038160243848016582384685257411843284801174839895043094532187110299270536852850614342808351911811851395100661354506560440042930976423658379849291590380350879793143427854820213146827812264197935833110985895273925805182250627248466468714218151186309749430479980167794522896588661764654631901924552972952305612734198313072940903285070189968742703561696535296791075550562333192114103673692017303970212233903483345998390324504110998244319956854490236726809627491929446117533274455291232280145987624294272069048929403218524601326692625140224381586081531959131181945108983293839515778827993768082456689518572692653542411877900229186340701581649721663178026153710192457309295447721365791322560538791755776786182899983954585026891045440368012202281019226774940234496770108272498091313680012204167861303574960904649869950242915359409329343670565667592149019220488798334990055387067128330285613205299335825052039839495556689880779532348116863622324753013522320624160093484817387074258928348017468540257650795742123970993918248565180687040362533212983981753217305115201684336232263160312058538152935609217500360668121740930842283616709098909109833988427260728421831310107640217040056401302948651492944268597678531515627785835957976246210225424053580072680632145240694487608061232463549084779239328881733659191961712269423023143498039431112852579785955897230162621300986853363192453790075179450790843045040370719066663611750699842751480575631409960216102561107255752716425850774246709905457482847234083657916075165730672730982036257713407906027553360210760544160153311908625305704385090636961012323291391662359162708831918730943510836202912683735333380253733182856094853722671995510124808995258496252966275551330709634248320125240694068693731629383512625194642809645117817467957069530597735071135920983485241921817848835975682935645763798673519116024184656711084094117205997332336426222153761515707512132488518112433490472393764327976555323767810162073392281805386054232178839802775515327133827792657615004351719867719858514969502005418149521344746806321770685987806677911584919765189579573376818807243314421310646213557874940657667954574262537699037344496574109686418113932793450397525234308058382934924031722155297376152544283642005060646576919636004413555167890565757852231142854912499936106084357611110413047385672481694266535797323957073666185759013203407145727602184453805100060237474887359300316821031490916240017726132215974121072469688463172836941005019808731218454039426568382005484664664810861521274186116850996141192807848949984724386954391745158228535090292262844999897821566865535467040303415661625987108773908099525414572438880106153702807277765403265091242480129301101296324668564018403088855685415372250721784229497649002277498102126669887354674204280964818580080823339358185766508859168036566489327887091019787096889909971936766744777)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302367049979785758315256129862468828992528968052101787873,51628990834532885903344545441292765634240842312022296907133154,1904773556778643600887152672546071904733961795053127207027932418245882150769570019,85078461948960988030855354577700204774,64474454458637443940432366166128505063,212686865177129276496447943445840834797,1904773556778643600887152746201641761719263899871842828862963904464175291796730094,3464762926379948932901125886105907765052160708554783904691810212950257,10714357137377793815804793144663004888342193873273812643065240410792321910815027202489171785330939,57423059471450660043554890549347665133887463470842744369676580995673211190465081037167446053233947307025445597437,29856974723799011426673701659521289,51629088959144831083786263492222966990782658689600759289262389,3644650234838872560057064108347,6302367029883870614294220511835826137347400872773320192316,1279407805712885175299878885463088224963345096808776698763513633740253552465238067556561891650,51628990822558802453441903301953241475506186090587004058120515,232516304045699780350669821396411510021852270832714118396663416188946684490055,167502200899823163720375942702526017864,1904774467699542316377809004694077643505961210793979117657114346260356623164682577,51628990822559898579669901479141894274190163214163080725311826,51628990831538268513202970831396809872165332013056865352986965,422944693161614859973281957629086239823760178043898770624619655510,17526121473371511968435389931467096,500954137036049498683407419134532070322527,51628990822562822698014492977271237613014980399142694552514912,301058541308287835116974433,6302367047422157892986176022976271124579516963376268751257,3464771155711938546493891231322868101169587189095614917218936374079962,51629113479063984909734625236557809749065824979809805739667932,91354825628431690690142161770384411806582801576416,6302367029883870614294220511835826137347400872773320192481,33650680702579786297826,28383337879748540895375562798860190417740547034349744884571867041791652328,51628990708808668072298254432959087717149907949761239278432745,232516303317705518088179109813830754188959202145700438987202645049116610965994,36750364160313419182571,422945496753236632006761607205248755761383623067167192874717458924,118120117475763177389741333842336319004663827298198808236839146325257869909213862914108905328597938687]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 179868774286693807063327557980650436625508621622571946817582232948776132284787073451921014904098336961010742458810961463670260586067546077803940484757935135672709160773787251469241462672782853030850597582897402087373615053765721380527069210700186494252383088249208171262856508726127155808004291586218570496686403459656242623806442315561199019434382318411698911945809088815982905234746272175374066023445828251594249784502795581358525940571326259247737139337778365367551530950110439012014514265284196322527220578297150215051849832748320410417640223454481371298604848197222659570491168825043114390457820655361999950195856966587140678003405342787250204923019427653368386302620499152733392178794249771374643063439849551903615526772599594793162988257910514833955398682322715113685380560153171828814710948280312860248119494842746761852969809852271486548109532500605003468553117411274559185816978305431103905129980447983951262793201284648293001049482976916936643329770041019221858807659776366366009759861140617709558957295143758413112845290900990651123925018706261067916939498943019648651098259325452149195761046346185328057500611197282028355577496920621597432123734595910443095513753874959229469252314998349055501499873316849121120568808684761268968244775537235261774345458676948840333932541851775463436583797005250945695136584015919597157388433142337686844263442235268815531876048044267227729844447857455529050627930757805325743852295379374233696734188991845094747242251172222714628518843986025984055981902124592135508680198084961893887720208726394360002967369368068538192610691180518994218724438866055155992812231413603296407301494891939626017072714806671507213802652996382632293531273893951283270531969717805338731697742635167009415590800723897535790811482525805148656117587965238069760730992944763803691937950068693944198825476060301476021754328149271850297137229950057519237127318624872322131793028456893724773002397272734319708968055945198652365717998279056356725444358218473491968967193993217011521572911681350089604914155205600175887162105701229097782017149365958509532143491377110364325284152686526880535220169753779864136477117960342901342766866799153846968481134029327489373938093524824648679057814464912377160215913834689757627352059975226265598335775720412173176945992819863585689005704436521473677776791524326533961447838988714856483547495096176399269243198556503575773848257247116850269418092022817353243321375110538075853322322654255000896857966806670284933633769104458465050355023061668471441598884021725539680483956507429028561614519284785759029764300257604376099000294667652494538543052237089087196300917231262768451277042223114252534831690275741924037884606471380722100378923773256214101085236572664917531691897460903278461582951567514571531386248127632513750233009269221930231202846186915902476010057949851100517343235160719760908963327906269140267702743109871251900055748988831575993560107643215929727041483486658489793428553721797769682247346617445745186689932739903387144403380529151563347398077)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28383337887976062774663414699309285609031164441322737145506289866997936658,51628990708808668072298254430687418160967563059685028342313492,127827372120306836097075274047114853214632500140656763087563724210612287252818551427215950,15603927260779643347865599541298391926720294979943270511490291129809023784965496418973,85078461948960988030855354577700303567,44998826490782392610015240681437352117324743881378237741052636,10385851577797451747321279836762848,1047160340136420964822113531535606286041837472943091958893739049219071175297776798143519568709,112925397004403524069356641052931981746860700665163940899772601999866453305057817794423751303098053517,51628990735749258682448876098511900310717274056067939663000569,11240795275695449166872692585162831075474191356,11240887857754908645299060468868765737030562815]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1185285714683528718837177807321724579638537846567225514583954868653645589003839750240919041283652768751283228123676374359546729985439719156495675533114949961174941557241409903905058012928242980953997559369656906848305900374723307357707988697086338575875403035049575590218813331663205140790140746201997428561448619366339453746183082192860725684670192570276120248987731572151188891109449365923114541967553125623004725929734373926531895381639322991726652827099370311038295152421604127393504873002494122747608165138080887941894939990371290431600114605743332917487767100060066181616819053635717324109733438573928209175976248027413348922287208425071075174381505661785251574273394722140940604212840841040040036077323177998422516961148481798606272519474904346699538824660598946482967722041137044665561785981190893982611642553295507910493906824640503416176729232312366937374768171003681807159198481845331796862315560825371581165664867242977856105594743014459104994688641179958718135203476138237149310313312226455587128356764929700230258785614530377332231466073706585765948264721252526451843095720379908127328058846482023572276624254489344926250010947209175378454935557980179747494883870689028230782785874369284931739204108492774082119632052089216846145522066809865205506417947651897931394703453969316978172335032582075609432722608180212407714010527508427052424591107735441370524430660783412238468392212230461156113052724897586131859250031592681782870951329476496288876125087022200162789302346415221158056836703736217706538953506656419031781749951288658937950291264142095012274834120773324181403878386338408260903295268810565174373878486450488300465844467715174053372672814761602075671885919034544770765818545237711815279427310173064763996959236878036291065089754360817270570489100336292580470200921555771490061874390671557996747574529623669054733201359726164723689636819530861002139172979206120359139087336336498847909184591185137793962721223129769415753442578467176559386960315006976118115487306393740873125992287389800578325451719167738761610852926405731835846593941574580656533780885689078607122985585632953755496333305071171163085754480792819484410855865193398069059434706614430560901183809757777496085839099618779226595795285163977608724962394745227877659450432870817259364138127183100630478497846157330064892362560363158983032967953926038458410763904315544004192423599071010531140879232934563979569290530602136879417302167675683858267637010905818621128639246466344160587648271515628250404834382625133445407119360892258448228546747410753813132553001370385624763127509279970379135821075188324798593890149667863826486582037869291031196905980314851550229912196768132736204236151748801853978069770935892066620953418329216786843961363859195628632416496329044314036426220622197282307074376483332194558925207644691894599218394255297102536)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302367029883870614294221566560739608492043660152034735596,289508606431097825658254418088611172340941796456820969836958457734193352586737,8578361954808408928353159965623482224690054217760466742929608757333340792797148547783608562005493,1047161832409716683615386821778117663066865431956997557558564932387993604961992947753890526718,1904773561748521065806356311248164472366877053736759980311488977426324938453595647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 22241613898317635914170308115069261556992483933550777786452179639742397068729757918916964650974467579860754102029751736508160029507259755141548701486142473254084120625109165392163350776880619662130878126558202723688781896142758642372718227221298613523061938749758376928013694312160297269090663519912569314568938742112393538325734161845864127040113138388522025540173598480079497167892222925826741626693130449865218656566100568278756787971107345499223163493063198360387093461018980499863602846976739094019786873935428100134871670569473699944238871146055072425648351953122747729519839367473777622043223092094543719258879143092985554073515771225085647083480611017002066819244938164517625097505931081126349827052193951496775713424510541766918029823123540172638665000799613084657442484150913840540557956873477395198073602597229115235841932525823065638970553182316955434658764439750237018759202640621643627764300023336749308290520877034818782214106894764992624111578899046605139278825562392548365872593448610863240848294290292579606666435619481231222084394761367525406605482090422775723321333278305114202002732022779946138022440219091455788544585253166218480817243995999581576800666625457835860183654508357432164863851246167118745894914526343411283474908390102349471107893050576978281242182886467794586346709882186330798802645870099449953671734741442843002812694455010103107840304203010725509363772002385259028414641606884093122338716138413182938408666691257360923879133387393803237265164448104944915538036932565759260399627684625473746806857896090251579512973130640739787611242281646542696889544477204120034582192836233820564813942511260632484423823859707701906817611936510893898885681206960870443711019206480409614098280015958405951722025719735409543820325712249594508101911350227885178578820528746677261778151661651121683377753047826604041647130333473762516103548535205306972977627205895927557929258060476170653114783018308535115288184224873962772863639276550326482801860632242384827604232305715965796930344498666252849306997352994523304194821065167938253259839696037643467748460105927318085419703732395351513619237826230298117230948091483168101128953567568873951489554766341444933436001372013042951700531416603312975941373876263885054051918003682047646867522747707539341642267307329252098121328880334918186494439325885271932718984467518653141358548179676728777374675311000408274742333688289785738488140152840802890463671779241106675276235018173236352095358068070301198881328932734106752192578280232888399648775481859767368929094746631093647489892192493105138348376625223731131503632829941069185698755851524543791876960029040171976585450637386965342943018357007326621353325787673457256768027423266738734760519442820469288258085135856425711843392536228394951519157748401692537499085392649819877123094098684271526568)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912587015090444897029109471418302129614047065972]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 373 s19 13824 (Replay.Compact.unpack 373 13824 8515192986738470546752332622747864279124771513323761722814582059486404757738861104231067380685018002240999267141638393504053243156181908494275034221324250020372229038102249473845296919386477160877070172782043090023942284097236635688889108044205532480458791669604978630374372048724245975969304235939578038500758150049803698388555481988770130848854691378165493607009035917537849939539800739320421717942553992229278415779422369084199586355064917648278810759895122218260339755184176828671171577725885098677043561256158266289147027522624658168733556379282798948427304989917782082438283760031718344769539730252219443554335939685606176605759118572922011590271626776604623857567225868177924177089963439750925618461511535236369397574070959277933279157725146083222376809296618759523828290564513248211966530531811791493344700132364836136187070311795175344459660671035269565118969013807413177607474644066527815707979316600680553331983303321854549521521126624361253608270493712120209461825648589442026060078324456982666034402888106111591636100189216934812105149900413178031996498089068307834723365016159820079484442868583742418834543633493437032164085017588219652734229027782746240263689207656708577939045056549299541004502296650571048890192089799904885526452159685138555142003318595426653117350422310866164321523532916956979679549544914851301592032073341670848173345422901395798839176664841656644298302025434596227127286717518033502215811835712304565379884213399908367205054635415787479838669245133745073725942135886335864200187438051272355763329004890889796324842166710519942687986943720375684157012087758201221562220471504175082004209321065098108195980123611562896043592555516541564986005702413190804474111672754388480215756651043084496153224216328954161718333158574616627697290273317512779436091482250995335589246355963056354014204146261368161532517468848369468611099808500927054975014840348256855115977505390565140487302514108986139513838295075417435016703746552131234059226880944310212329003541975662468649778635155074259221166386302067399624385644033)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630272994761094826822920293109905706916350123471905696514048 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14196
  rw [show get s20 14196 = 232488804171798923630272994761094826822920293109905706916350123471905696514048 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (232488804171798923630272994761094826822920293109905706916350123471905696514048 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=124 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630272994761094826822920293109905706916350123471905696514048 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630272994761094826822920293109905706916350123471905696514048 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630272994761094826822920293109905706916350123471905696514048 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=124 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
