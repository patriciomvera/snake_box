import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (leaf 82814444134824463330082835) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416425328771) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 84023517546404981246148614) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 32437673631771) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618171440365453450) (leaf 18143888187405))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 88521357582479)))) (.fork (.fork (leaf 122606352326807) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 28040164040707) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 1351717) (leaf 55528088969251))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 125905424130211) (leaf 125905424130181)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)))) (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (leaf 100617059377319))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131403384938639))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 132503030849705))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132503030849681))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132503030800529)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945163427))))) (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730988573316399126)) (.fork (leaf 101717107957927) (leaf 101717107957911)))) (.fork (.fork (leaf 135802102669463) (.fork (leaf 100617327796375) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 66524279021593) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 9298010295745849426076) (leaf 1564735)))) (.fork (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 69823216607263))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 1581121)) (.fork (leaf 106115691421873) (leaf 106115691421857))))) (.fork (.fork (.fork (leaf 106115557171361) (.fork (leaf 106115557105825) (leaf 9445602264933327044768))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 59929625469003))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 51133264076821))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132995510293) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 123709622509781))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245001371))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 51132995575837) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332689952801))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 123710025179345) (leaf 123710025179297)) (.fork (leaf 123710025113761) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 123709890896033) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029808136231) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 1941613))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722712109) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 62129722466349) (.fork (leaf 139104396091627) (leaf 139104127639781)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 66528306159717) (leaf 66528306159701))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 70926621024313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136904835801273) (leaf 9445854497302812360888)))) (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 139105067049149) (leaf 139104664527037)) (.fork (leaf 139104664395965) (leaf 139104127525053)))) (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 2089087) (leaf 70927023726687))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334))) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926621089889)) (.fork (leaf 116061638510497148659564608) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3375377))) (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297)))) (.fork (.fork (leaf 3490065) (.fork (leaf 3358995) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3522847)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3211559) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506473) (.fork (leaf 3375405) (leaf 3391789))) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477)))) (.fork (.fork (leaf 3522861) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3350935)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3293509) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3457357) (leaf 3244369)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3539285) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3539301) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 3178881) (leaf 67)))) (.fork (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10201653272))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 17046757502))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 92368640737296))) (.fork (leaf 98965710602256) (.fork (leaf 98966247473176) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 98966515908636) (leaf 98966650126366))) (.fork (.fork (leaf 98967321215016) (leaf 98967723868206)) (.fork (leaf 102266661453876) (leaf 12080242740))))) (.fork (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 123159530176596) (leaf 131956428636256))) (.fork (.fork (leaf 139653010145376) (leaf 136355548954736)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [9, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 24, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)),⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.sepC 62 (by decide)),(m.upC 62 0 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 4 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.bitC 63 0 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,81369497767947,310099059052556,327691245096973,362875617185806,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,50583172648983,340888606314520,340889143185433,393665701318682,85771840229403,94567933251612,112160656166941,367281180872734,376077273894943,376077810765856,57720213538,62015180835,53959954468,62015639589,178140481753128,459649822396457,477242008440874,512426380529707,442056560644140,477244156055597,512428528144430,459649820430383,512430675628080,477242006474801,512426378563634,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,178141555494972,204530908565565,239715280654398,239718501879871,459650896138304,486040249208897,521224621297730,521223547293763,450852653797444,521227842523205,486039173369926,521223545458759,21745864777,25503961163,29798928461,21206896719,477245766996048,490440443531345,543217001664594,477245765029971,490439906529364,490439904563285,490441517404246,486042931925079,490440978436184,481642737930329,244119231500378,525629111111771,543221297156188,512434432610397,525628572143710,525630184984671,552018464051296,552019000922209,525629646016610,31947657315,33021399140,31410196581,31409672294,31408623719,33021464680,31947067497,31946543210,31945494635,33020809324,26577834095,26576785520,22281818225,66311590002,67385331827,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,266113224183938,266113223659651,257312835670148,556419732115589,547622564827270,547622564302983,556418657849480,556418657325193,538822176313482,279308438048907,266113761120396,266113760596109,279307900653710,279307900129423,279307899080848,560817778692241,547623101763730,547623101239443,547623100190868,560817241297045,560817240772758,560817239724183,543220758712472,543216463745177,279308972953754,560818852565147,556420268658844,556420268134557,560818315169950,560818314645663,379611858025047785011482785,3723878398533908715133967536291,295012731564574974149791909,311907879299243541086212263,23909610725211147210920,2416152746,4026765484,6174249133,10469216430,36780085424,38390698162,40538181812,44833149110,3490025656,4026896570,11543089340,37853958334,38390829248,41612054722,45907022020,129757137703109,129756063436998,129756062912711,402469311058120,402469310533833,391704363136410020340699338,391706724319651455163306187,391706724463766643239162060,33650680691584670011597,31289353326164871090382,33650536567599693697231,394124871286943072905269456,33945864629959086248145,191337842970834,200133935993043,186939257491668,472847183614165,481643276636374,468448598134999,472846644646104,226526510551257,235322603573466,222127925072091,508035851194588,516831944216797,503637265715422,110874169567,37635807919851809476833,379619974628471217820340451,111947911396,102821105893,110876397798,114094936295,461828554846805744978694377,494455678061052546466844907,3644784427818549221701916823788,2535534551182010454857556201709,2535607095586705494856107430126,295012731600610359648588016,2060145022143449308805405741297,2139382855178826834701491671282,116241895667,301056917940763964056211705,2416744296976998214624686018811,291385511383846930658562302,36750364204313750999296,278084965896596592349352194,102823137540,84567363846,113023684871,110874038536,297423793991242605182685450,309521760167592166357209355,28042366043830084112653,229723062631056051436032270,113021522194,2535609505025548435034754519315,478750269027835068952154388,2535534551181992440463342178582,3819501137640591640,2535602251470738818255721337114,308304126367774272855937307,2198811231504886504404969623836,113022505245,2535609513438380717716632736030,37783417958417406103841,2535592580064073812629827588388,170161387127468202615645079795671437608,2535592580064073830226040197417,470287788290532664729211179,20771653705709708188292620749050159,470277161668759962972721457,67797605706495997883648211980384342325,309522645683378482929439031,84567036217,3119739471842978618173023195450,664302963572076130396118206641637491347771,3070244840157428127491185905980,309522645683343298557350205,2535602251470468586882500366655,2416744297419774144189433155904,309522645683402684265075009,1881890119114936044387171766594,309521760131563359674536259,24015571433298488652639064568369476,233350725533615477018628422,27009186215327559356743,105505788232,3723877189608053071708579172682,170161387157184808187556202357419348306,309522645521242299274334548,111948763477,301056475002715806500065623,309522645611327497235796313,37783526058004213338461,3783299521305122734857978089823,309522645737421677652578656,2535534550296548722723844034913,3525797111177821447951515521378,114095001955,102820712805,3723878399419406515654096589158,1881880445346907620353327534439,308304126367774272855413097,309522645665377284733538666,297430878405763610013012333,2357267557714277038278685790576,2535609513438380695726400180593,2535609513438380695724521132402,2436495720376259463441191571827,10304078169458791172989369094705524,308303240906033336071000437,114094805366,101209903479,2535609513438380711117683921272,309522645611314291016175993,2535609513438380717717438042490,33650104160455031427452,36602664210315653419390,23204007592449161808782309384982914,25475914766626949163754738743677316,101212262789,3654553756333927461526159757702,23041728504950476403144989771960712,29856974740725743986936139547644297,696982703330798953933988280747377105998222,3109780340941191454815375233423,99062550928,70456386216624323759461067773664432532,23041728506159402222755218484400533,111946928534,115170382232,461828554846790351815905690,30992789678531565930422283925426587,3783298311641415349487571767708,30992789678531565930457468298039710,116242420127,101210493344,479948568225676996370370978,301058541254246842370396581,297423793991242607867564455,479958604479581744309408169,70457359891139638563532955323616924076,309520579431803470082249133,696982703006230821012279327862065770959279,24339961175909507221069350174233008,28558900509164714169720504127623602,84567101876,73112570400034631188710815710216786358,461828407164757958756635067,22717170333583424789525594194350524,3783299521304960605267365433790,114097164735,4209150892753042071183292895680,115168154049,3119720129029576518541408604611,2047375332365407694500056957029573159162308,3723877189608053071699988222405,3723878398533908723922275439047,3723878398533908688737902825929,33831653486935998356113983395107277,25475914766626949163759140548284878,22717170333583424735482398665904591,28558900509164714133691705498046929,25475914764209097614608468057952723,30506011840789780536692826153062868,3367345621852282965716307153365,3109780340941191465814249509336,4129840511328094432420354724314,111947452891,113021063644,3109852885197285618142229107165,114094019038,113020539359,109799772640,2535602258997712979467032629729,24583548243775866126092999677252072,24015571418791378817272311907095018,24015403004543193405155310282772971,116241764844,3723985992931854458917058515437,163514598081719703039442596497687450096,305893801864919384413311474,34831632655246777520628,111949287925,285340734711801393967174135,2436545287220325404174139560440,3783299521305122770042350178809,32470161148251430588923,2228553225847625515833628430845,30992789678531565876407674893996542,3723878398533890716129426149887]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1295514243822686300016100311547899185396872226392296735172891419661657221797357531304382399531539918460103290311573293632542874134714414270731949641703333812476402421510103658671910518550212961052733458557248750672468084485275523271847120685091567498818160539802221426891939877991196349382947678013213448130513164133688214323456264220860946429106207958866310529798386353211040627399123890940338028337850038673639170513464753241127183501118887640990154568204061193864843993486355568824313221672308762104926474540148986001444427697361991449299562807657168446625689703521049667370325430020140439479616304025459352711830741678039787178295211377314092813366637743453100316388047262893218815082977787489453988359784371773734998520452630092957365761221723371635360427986842119348379439572824991470417263909385582961311195091008869056066618968635349469108133060102444527916754215626753626031206284843638258995504169234921708728757147537951425770759077634434694858532094407018878296176080624880781061246027012925985146863563542859631055207033941078265316149862840765439197947920717324131695344075688399020343703800154734730934172188469495944278294739621531950359335962082525635424741165057570624692129714987537911085498423910066582171177796595399719791328677795036676209692747824419937594671671138699947379239239198387107242652480835842232695853179602518480809280107592491147953587154160483194480165347235249772295301113926751778576641748558078076508004792270373178130717488871407069877189915334374150610536766321643778924901914765669378934732377013880510858955472526040928013324025534868098140526384080097696983651913705216276070154056751554906307588064570499386950936663362977928016104064477716814671340925121941993103207529439819669421611344474821304293013806625863904617212754654082813286274216248610355723297180542811297328877186179180482367232259685716892981381686123606297444674653118763487508596580322613493199681551096796373478744647725470410356791303106133019859820917007032870216772170123093151030884203775481743599264201694986633622395905620786648159591523230106979314828771548369925740785963864169455989042309978117395388848903435112333334256052839602854357896753865474107389032063486040921476161487302323043363042055723450225338570302282571960055864206234643599038463116783956821023696841333816141982014433555549562716300746519220562614472047168184161614668758611427169625365887595015351921290817715569631013141386838090429521833776173066819383790890492764579495626597018945101055352570599367748169159375069994340137636240342567373459727603131703513132694696303416236376343062027153914412962752574580084484825971147206725060906620253863669097510370183588698332814547779913919682617671454569001203609676032774376177988542033584644532238205358404257329507152503898942248576575198595603639887189048112750757176971667796290820781991668662100755875935528542689945855027951258887499681281410822588751967795909760990703781166102242117437340973065541435731533215922994578744546196380271633760034571612466581090146938598754992121433232022819307508429374309604827428230405654956134606890230640518878259223332410067950108560318185639793356972337958940423852462598023540104649153780967034158837095335465923639099402153566139504182920083653156416227744647776641404450034473045098849384165485022979009884796778074342684669103412852322461764256985707088851023771542654688963304881325363498476175490358549343657705550474612685019218684349121569111467200312372526405817170113473433269437637102488884128098336543900710115536822632242136366782405301618007910039525654302077236026296481875657086319060964727461012486612629942073043528420788505885424517263138349601136113865944691686826749463806660391848905688424333663300510476370888573424297473817086706758872699232412706287695946713167458281836792702388701498770166651439921030919173707688365060540425101242440977239672682084747597521088490350913635717457305496030145217464038864504600275284748204868776422257460070630867866832439913395718466850442921245955767316216731641510327660214513770705943608244349039743057018466674531041185404158248131026978626933607981608857691615952193927914398537629938697561982606436180175463001917021127345332269278396867808235736311854057748627131147823182159821997945976786402574074075199707626783779616725877371283375919646181230022141234515632332468126722)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [454574999821002989960434176,379620269776376397172642306,3783299521304906568672933286403,116241961476,29938104371886057809117016161915403,696978714916565614411619260651752140182030,29856974733472189105270564448539151,85080409535713575534448343484636205584,32321614270791040504340,3783299521305050712447506158101,34240472037204135481879,3793203037191682791817545257498,32026394321216353145372,470287197922664710911758878,12667307891352947544290165751125940642894975520,2812779908058520244229383787041,22717170333583424789525594193957410,304684728561435151883964963,33060384698677232177701,2416724951802412891149093474854,2466254643221779512487256396327,2515763782460643922598067573289,2515784337298990773604500247082,2377097571032919189162559148587,2515784337298990663651726856748,2515783127635229228480132157997,2377133843235266637691430244910,301058983453607876630286895,308312538371295651678523952,278084522940494462989242929,2377115705658155273132728521266,2387030109256473998780303807027,2466258271770738336373847757364,2515764992124405432542358540853,2218641246004390513975471247926,2377115705658155229142599733815,2278072040624450910164612682296,1393962083348219515827364025311779136082489,170161387157173929478096823612882948666,2387030107042252196196579414589,2466254643222374047011697201727,3644650234838908650420291539521,188758245818256041771140290495912907331,30108185147923100734020,32174472685761461817925,27451601799733551108678,33945143970446965805639,34535655962384952005193,29517817271173190390346,31583672463447323906635,29517817271175069602380,29517529023204852634189,30108185147923906335310,36750039967126250623567,336094070185619924984599121,355439244482743809409618514,355439244482730615270085203,285340291935918021595533908,309522350535479910311268949,279289906697023172663087702,1257819624170995367112986006103,454574852247050402700890714,493256788495342665231176283,4090253029095270880087980479069,4209078345839049337029869605471,4209126711137056274081923863137,115167760994,115168219747,113023029860,475112864947218479671546470,475123491568991181428036200,489619974782594029768020587,109799248492,282920816586820935921308270,282920816586820932163211887,282920816586820940216275568,282920816586820934310695537,282920816586820934847566450,282920816586820932700082803,34536232493508411921012,30255578934535570723445,34682797512225863111286,4863988760683451001,26566446318966466548348,26566158057803989258879,26566446288180140970626,37783417951811477475972,2505885652097600298778958631557,18661797760682384564036041998733958,897986070980790432665326748704344868022670013302510219,305893801810869576514278029,278084522940494471847613070,35569448322215824233104,2060145022143449308805405610642,30506962616218127946426125511299732,3819512132756705942,2416735833167861145145346495127,6253324199153043715372595002687903938268783653253570761374,249913038346299138246847887147439755937,3070293205454462146271476519586,167502525477800362327216208234809528997,155537688445777277236280410644284052135,3644748160043960782833118089896,32174472685761461916329,2416735833167915194939288752810,2416739461273719753907621892783,27156778182317086839473,2476177510334501916162689405619,2436525944407211570107343934133,2416739461273719729718365950646,268409573888093128766493370,2466254644403037725323146433212,94767059645,85080896313483610685307660606423372478,411048357058066173695496896,2228558066273847025726294823617,217629080951294460194755267,2535592580064181918812093321924,3723869935315049452601081598664,28883300214535773545715035251446473,25232525848965277569521101042520778,3723878398533656513547049145035,2387020430027524740010880537292,291384330143556117121471182,24015571418791378763220315990954705,13381498030712307042785047651804324161397887701,24339961177118137820708011818652375,71783180135054858235495241966531973851,2416745504574418062178744144604,29856974723800044570495395517993693,309520579431788082558931678,2535534550296548722721964987103,309520579431733082278367969,291384330143556117121602276,279289906678997778231399142,27009276309303088255724,27585225980556892053241344731943662,299847992103104139846980335,2535573237251068082550569997040,2535534551181992440460926030577,309522645737421678457885426,3109858921414632362678089487094,3733781917667456045622029193977,2307797108824709400086336639739,2436553755900015493231129432828,18662045389798590186077983648387838,1393956766192847460915920222250672858993407,37045314008291889779457,295012731672674566862410498,29856974723800044570495395249558275,272040779520359225272963844,32911838036754411623173,2416724951802412882353000190726,295010370201160965587342087,1393966071032226643761998914712220319421197,309522645467177112707240718,309522645467177110828192527,164178806342230369442824908656231453457,20122596786517113258000764537803542,298634195532362128828273433,34831632655242214118171,2436495720228595419067758449436,1328619227943772032706666946310245002646301,18661936406338383357950305863602977,34978918342278345528100,309522645467170511610942245,2228552017806835285577062617895,11419370057883928557015418172990206505668514603,27156489905753658495790,170159439808138473613353339478115488560,1285060426603059688532028858361087620944689,22067737067318784428360186361942836,1393965406093581490570423001147652433384247,7356864646146765486852375785961847528991180199388343571259,2416720116099134423836301366076,259947093583189105867264830,276876482852898333780480831,2535592586705766442870347633472,309518217906306064357266242,461828554846816746537980740,1393965405119936693077053716817643965125447,29856974740725743986936139279143752,2228552018249989541686609056587,19311171596153290128352630305919822,2297896001934774965064701186895,2287990063768852693607158780752,30506001937269466199600823354561361,29856964820279730287453196325000019,28883300220580402643788181124977492,229723062631075845329589077,301050571432054504695731030,2515764992124459475737886987095,1393962083753946968706122509078540699964254,36602375944750834127712,34093618750726335107938,26566230119793120908131,305895277640419090263315300,309522645232919560387007334,170161387157184803759869182131056546665,461828407020607583086941034,309521760167550372834743148,3423140386208715630,73112408130840983329384587631895942000,10304672454430092956116870290117489,10323273131373531958878941419881065943535282471914682127224,2278081712621303637556715983737,73112570400034631188710815706995168123,1393956101173092447338212539652073831666559,2466267943767591063765951058817,261155133526676654541411203,222466703393909317098967941,20203587747833760903694381546607494,31288920883831541240712,233349840089919731243094921,2515784337298990663649847808906,23203690676168195185877944975692684,1393966071437894677935985487702094467699602,34241282748907394601876,696982703330798934589699265315005591982997,2535592586410672580881959850902,24339485793635942417321298967958423,24339485792427016597706669793252248,2297837972757563686720450597786,80808416155,93547479203727314449488581177599095229110697792417,30506011840789780536712617361970083,11330020030572721584938326327164022909195162537,290175846811662643952751532,2386991415807583766335438623662,295010812923025336249750447,577178715886279451109385750502753301631921,309522645683402684265075634,631635859755516942799583184777927449514933,36749391391605303514038,305893801954896804196717496,229723357652873638582653886,32617194543530491057087,2515764992124333300174819038144,309522350427382521722147777,19554610085816718812493737581876162,1782829525430318214067821089732,2535609513438380704522493203397,2535609513438380717724418380742,309521760131583148199023561,1355848464654430051046900471439995635897292,2535609512847994848568916415437,262368634679266714182947790,23041778062448813709110373809427407,23041728506159402168703226862932945,2535592584787088910602568504276,579285906007988436431581652728403278976458865303760303301979673566,305892768721132862574302176,309520579395704286870016994,302264220284781517201019875,238184952586128548187149284,2228552017806835285576793920486,170161387157165460799181430658956923883,2228552017807249618943145874412,29856974740725743968868964479964142,2466258269556516533790123365360,91545703409,615300976753017211059428764651775691265011,275661653210286653181662197,2515783127635283271675660604406,718433657341229006252392696941217258831015038464693240,282916093842033505268503545,1252388663023489107927883102951678899000315,296215310875440560202355710,295010370201167567222084607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2359073935339079405741756521539938771191961750438857959576768291326799122072041153776748821861960076396004789390164248441722297269166895449061170695282957760367580274963717723297255773988144694062028997563834215505500645606907697754037706435434641626526248279407758032939292397570481165060845100443118550187316757140636730278982818540048224583776672718108154908185012783658671675179863853712531196026323925061990604683962240327395367239693990645226251467971284901844240046689537480993043085517498769951126412927095485730991784173455368174691730306025693323926154986299737749124891966911059912881006663711758554242239537833263655719285701993282188523253986846970771841716453206436232769384031042436430428095101151337389779247656323816459812680823420903774523323031873737430720907639583824922320128590208861775060172967845147857079814018328797530175552813004861143002766274824711927064699807816220464681127695760824519640947166100473199328317515129769806739705490817999136748294513004886670816653422941511694350062223110737586755604297814818570781669898849839390767803962584634457949929310904298188727668880675741063331141864994213492256781547369495231849623531398958326646691520409100291550951135871917487254431875314752561588295792859471217479501630575693522720589046053203176973899417800617778009144109444699315447042496121071282768554411877431041247926371490237041151112460725776590696952732771959318218039580832309917151930482236773953527906767574078785522397700891288348433851177075142773330547464986924224166901284920061228797995485574526180281324819309469495126227540453527724056540331696309055888251440963484024295253270960206953565821495085603075120028921606913519780453643896204714377654905172416208584695871503860424542619315522075946038633469567937093013013597230835960809023309593177776882914056303821289844200343840563474332579193197420180001595053309680949608599496752365485561559369597553891499241761808214497629253680918562763283233536274919843049891705818846156167832664743432777637857801968784680625534204591084943638908950492966138537062374089500656924709824932546188466840579923896149074859233883351860838180265284530262902800495573173407159457463620333405851481077334455783779848179825690704609860188698728566948194974231532252844234815562232232689917065788753290509888286765142191947391534397183326520510441926377749482678902518437589167030207022465438267241131840698177196607222861442212657578045500569411768238121366730181783635805055639326287558175035659490126607841000396515547670398983134834558148599932059935349108748797343430841285911414831927149010967414716418489638558549158301682281271582846004722311146899065611527948245723721487813081575252908204107425370249486205119500077459884534352866780557646481761595056034882731435602215096931205960932415247719213633936453928278787293845194164677707749403066764368497430033332177117195108701344546263592726035636247730039614061152688174159119130190721263008142684659404215606777562107830048004352007799530104610739996786959877992276652426945026914128700204329782861925715707658360780825370958806163305557992934030286635468008273874956939224952250295450037202139535331647624709425113687634507927718104149043940871130074272330512871023037044266948298242620598970519926069146851454353606766943725808929256045950118880002565883986372372884678737101116703548782723297944344254392918800600170551475628791202244118401914236856858453519121862466708602624149185208873320110431310840061665121201109034079865363549409557226475414366144786746730701847152732650474293666503042659987527120323275831157223876638672930222875475117714281483410226087125060516079729223978826237825771040674613064938075659336722493080319769665546050943583649782129328028523068483698008143884767125688905924560550524682639058434632181478602084653351289667816032363309597942370016673088137027130008161787206796116150811479688324884855599138126338955659378077460425829349683938866318471263040155463059864513711846100516471373)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30994037658709229006177070963364867,37783490022612004639756,3367337155682124784364033807376,1393958760278230075301446400603344334885906,24015373314535170207209913720804372,3723878398533818623342425707541,1328619227943772032709028327721058545832982,34978125583382422361111,11419364617353741749926377593423114454936720410,19554610058014967366795932783481883,309522350535486509255922716,27585225986601521151314490605311005,1328614575402279006252855588328451545371678,3644650234838800546445638767650,37340732067863076672551,2535573237250959996159244407850,76513317931,196735561181581219042491285537764316206,3723878398533818590357076350000,2535534551182010439466004026418,251485055405562098671293492,2515784337298918606056883622975,35273525725333334070336,15416473566350498960768513977291842,35422018535405181604933,30698553024673011176519,80808285256,281713661888824564560565323,2188930684470885247267555120205,309522645467177113512547406,1782829524102062568768185963599,19960278086147424687357187027768400,276876482798848542256010321,20041358196073043144845293101126738,297430878387744801109087315,272040041290279719398937684,2535609513881102575493447619669,272040041236183747312161878,309522645521233511772427351,291384329711228145885451354,20771653702080126085702002455221343,251485055405562098671162464,2931588307957733810748174931041,2446459694656197445091262076002,170161792736032894879235551397745923171,3525793483957514632296224035940,3723877189607999037300553323621,170161873895369779399682827203060044902,3723869935610413561351290262631,3783298311641415384663353431144,4090256657200985375872209491051,23041778053986333224013949181924460,170161873905238239389367442871516468333,85080896363065285472934564519535350895,85080409535713575534448336886492697712,70456386216586847059251190246918001777,77102688553871819059429653044181701750,763345238440767760225959042246706095839332021376259191,109617440305272269612466644128948348147298585482360,305890702577699229794440318,1383067065512405380930203855465059253359745,18256347677705395673207877080126596,3783433726238307566280238634118,2535602251470612715264715297942,2535609513881102575485661975703,1881890118967272017599482238104,229721881895320141381866660,229719520423813146037163184,32174472685761461982395,281713808976379604833342653,1842262738935684133750389150911,281713808976377404467909838,1355827192138204139176572763836292007597263,2268180609716298314190660703440,1225140153967493140759407840323118247449810,430393531643407235837727956,19797890041790804217986280237176023,297424236695074984881853658,309521760131528175302448348,374785747035486605189780707,1328615239042711351140158763148775758894312,308304569071606643158717674,268410017024282097609381101,2535609513438380704520614155502,299849025319003227543573743,1306833179064160693308016429454718853059826,1101550599175946048341196394358428996023211274939143413,379621450331966117467985142,2436525943521749829174854391031,24339485790008722218605243905119480,160191284663678515975019082395018630395,37488252056408373105920,33650104048291151484163,31288920806856328877316,2003751407858846420722367051300829188855048,291385954105731089848112395,2139381647728746745968543929613,2535573237251068084749593449745,2535592584787088904016773518610,165508845664166816708965244810104018197,309522350535486504961479958,85080896283817784868445319669868369176,85080896363070128997650544478802842905,1053714924651991962367140609291533174364189976364356892,299847992103141523242325277,309522645521213707139388712,309522350535468914121020715,2535534551181866324276317558064,2535602259293131190792571589938,22067737067318341706502417332704563,126291264657887623411987605096247203125,1393962083753946954199307821608169956316472,31073909396492041102154636983473465,28558900518836120726630940724335931,305892768649057676350330173,29856974723799454220641849069540671,3723878398533872686337485444417,309522645737417289002292546,10304058361208794047365393947596099,33183804847997072886505027500447047,1812555803146926324958976578888,3783299521305122741461758973258,170161711725236725224614084284528596300,34480938218527154912231294010299725,295010370147117773816501583,11419337386788614432134642862816273566355035478,3723878398533530359980925162840,23204007592449162097017086804530521,2080014525801965701904715870424972638721372,84415795567535306647334745246839346527,233349692191672781339006306,2060165574029938664904874792291,28042221911050895463781,3783299521305104727055732282727,2436499347153718307328715691368,1393966072005812075745988754526431707010409,1393965406418209002295562677122024068486506,22717170368644487329777069427561835,20365847024664450276893817008952686,696982703330798934589404045295049543488879,980081014338009270775059137010055346525553,3892301097835224281330818880882,3922011666748075786047642539380,3852687024548094490653291582837,3892301105805226659450063558006,3931915179092356450127590856055,1260184177003132663202830574301420334246934048705549689,980083673118519399100934949865848626615674,1053656457583983062156214042146859813224137335150679419,980083674092193914413082402358827340207484,2773165830933891100104580142462,8028959799020063963227816162058742427321308544,3723877189607782855722345993601,24015492194255641885658020816917890,8028823669456971748105579980835895673098540422,217629671805639133624309128,30505942512520507732433790361703817,461842574390338143584490891,37488107906035925947789,1383056430633753802210972291456324597323151,664292329748109851069134687919590429300115,411052931922660649335395732,28558900518836120564490359022720406,309522645683327902709421463,20771693327045110696104529946613145,84044819431615286615440956230155689015061587301787,20771693319791555742423152992589212,2535609513881012426525422097821,162184315222353895374032518914072778142,280497946928776286151415199,170161711646021862665775420028820788640,1393966072005891241042884659340017000912297,1017738592854262504650307114428086551234803611275040174,309522350427382523064325552,2921756107035486145809905489329,309522645611279106643563954,12489626120434094049241486668962744199593334196,28558900518838481963915570269689270,2278081712621898172081156789687,32470161148251426428345,1176138163659433873485695851937959815812538,10393312517625525684644153657955646104384705983,29856974723800044570495393638946240,4248862899214938091419071419841,90989450153756107446476001067462677499069895153090,579274657343784501690655370805927760746330578144090486994442524101,1393966071681323180664251965635030339425738,156867484309427892955262775602414491086,2773151323824055724554484127183,22717170333583424789534391629157841,3931915180125698449996263855571,170161387038329267855061087964217611732,299840169602647393511806426,1034578039103859750015131912709067482207711,89890959818077196696335304162100484818018070304227,1393966071680818090246858082231096278914541,1393966070950968268045935008855613278655982,1339498958034477301999706242413053505902063,70525884641252575978917860061091008819107863434744,3525793483219698919139366245882,90986952208937075476908459185558033358427266881019,6106198621552530905541503540202567706805803480179420042751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20602319293888341885721301168023490067765049420629160271300169497183603095567835980116818121854883082018175203287325745853191872751249927461315519399212152635198478881901323584134467038392445417444378213999858324427596768610884226279211120011228460114398214756702968208833842859311535325590832507217089197389079150947155685788829768434379636005221275553440305614941101060046028300319799030335136753993827846924300436260214846491140330922386472055074275234263716525097804350268904724377640540175432661359431337557607603160605222269295558580363762949130801056903164544609668118403574619970310463581637009889222968030106559406899516922268634524964293180909865528617395695308085278485703981910447577924356008986494802918265430304844830704268574199524055965832362832827456223821048620019093089802313327182635464893321519217147672503942151830122625952539975931593224732538347935879209432809885247242074207944651502909372012042061613665895028187688813031186002328497822321202416805217181738622582583867172594579283243651601225107129176398549031498709041432771524114425134532763845424036649514180192615526150370101874694445614167199612876713369968861105015917234764750023023164042735491261552074134060331299668913947601418557231276193322443650614264178741034359616028446925517147201531575902065103312709143021315452247409427020853806036789229317923784773369473952860444546521270465351292494677811834212129802293463547460496342501688540155482429700084693240124934963437456333537436124321759564015708740240258089187310218124574974620865148318959326085611417354756359115114882108998923588802479927846739939017894622096214475191937656910523699843817492764033796096092162384426009793850290801032256043849126641569075327006694599349393325190412713705476780751133490329902886196693963245842792657327507683454790693536928282222922193629819844324490840028315067246481783906925918786065367600567908898302339347581541097861559072469886756688881617204635302792314753345874031696022407193175810395519555483627995464873417643616669591701013977844670621347032140748245747627233983265372066874165502656551268918168701704392911641037818814839591413198719162575586290740561719100063241594301403374142020306384256405441341185909618922326992537807241885291470621146838722147864667777651692106306671634824178589781315315123229712602897361930495506744055855791275384897739628886255923687521596183015871619231201578544292454172239339213609487640199964458251479236974118400048828403482846517178051239623689621318877425829738129334877063315589350986699181808966352478324443898730304091939948915212559190810207149109011084842442038382393951688982768789755607116277115997103383905476460977587488847759445766400724571406578209211378624277158001340235495229491561186070013051525602197737703853328546462035415359465333844634490255199431411524766105175082983997579076377959183532979182516956121157630009911934396151101644451390634225067179402246531765969152107684789143963124625392686555656364696468013397977874683723321500123656635025703857200333344232943126938851050489796477071726556005123520136232212695813638261521475959325149457334859716374495515851871605300513448890709566860727399412424426840473942107328736447602193971525539314360850149945122307099393898983614182453289949204755628807462898042519633905262907827417694980073001856383337583622882020504183765238971472223340260445212958178435767170665319054210661372726640413052433882194614406373590207358942807953494186987336991312555538948878723827161905924263942525196936482535892045016564799800778187605204223120683161177882072461707652463784772440929498055829982763273583605903537783826142673694138769303299108449373892151583527464130328238456806119240317163722418594735224214924099547794383882712925076350975794637732172756328337789917347229655610294782)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [156867727846897155285511704429425464859,28042366043795988649505,1782833153240794741476779759144,309521760167611957566510633,4288404439019196556581108192819,162183666145628870042725544627421124149,2228552017807249618943146268214,37783526016212301485624,11419293827322010605549227866404197390819661374,2535592584787088897419703752255,84045845298562190862374791657851090087916928112195,93546855033417257203232485104320643388398434457157,295009337021345646195938886,2387027685648892163385697048136,155536227735901260994909964575054632521,2248733440337309546491374829143192973841997,233349987609708149311542863,309522645521220304209155665,35126762546024131368530,37340155633507915404883,309522645737428272843036244,28485069849815329576533,2535602256193159359715667908182,499298908349729660140623448,259946208121448173377918553,170161874024146981902586517886254847578,461828407164722774384023131,309513495017302269079623260,309513494891216874286913118,2931588309728621241824291493472,2535607094258377719380438390369,162184477422205975480976411516913456738,152878501950713003664266642183134254691,1881891329073755308344841180772,10385792179652536075982462998845029,980081014338009246594919431254381796038246,253908023169185266345754480522927445607,10259377372023350416923944852313926881718703720,124235667996806175365201220964949207761173017204330,8609116776830740130399568658452653408954062443,154872425163160478155640510516179900016,1393962083348219529121415898305214637807221,170161387157184809810473355275455305337,233349987663883286235846266,10749993766391024126037730654312190834850272895,10884026937243897532069148304969246812118619778,155536227834958226868817051710807217797,10705577402894659124512088974725938448550205063,170161873865671311404612862013901248141,1125555036386766078460650792080301184755764626193290895,29856974733472189105285957611198096,32174472685761461393041,301051014171944261736044179,19797979183146072394007623774639764,2377097571032865145967030703765,696982703330828668123036808334367241246359,3109852884902137712962876282520,1393966071762314178256939367953059848787609,2535592580064181916615486477978,1285060426521840917223159052494453521684128,163510459935312425456043873104591197859,86239034614556544972368269259655990789195521726119,3723878398533872721526152500905,304677201370999989695059628,10214906550055186811010843351581789183003989680,1101550599175946048341196533011340173444645951165175473,304677201370999989695059635,180784176036588914836150370941794522805,147561995675193791893482961208871524027,2515784337299044706847255303878,34978125583383227963079,2416720116099134423836301498056,2971186666981141018193452111561,10884026937243897532080031589239174628882159308,164843095772086630362388716330688976589,259947093583189105867462350,20771396152520121184184271115097807,222469359995307095705196243,152212265360055884356586795029101156057,6253291268230991688719442788323332720455344225141055428323,10750124446118440860217900116489405660535592677,162184396292547004707944552948542609126,20771574454571847336573745136375529,24340010752750362258767647353640686,6228780317216454018525914192090901258068499317827720091380,24795018356953785472758,11329998275099413162465079456464918405101262583,15416473547005324375427448345925371,15416473547005324375427447540619006,126291751455543287486705747296751392512,8028758329925448754842044315567442928548845315,229723357652880235920856836,12668304256735486116555657128088172229097461513,11107012587228209167274021444810043518310848277,20771713134079392663414082087655191,2535592580064181918811824887584,156761216656802493769066026936412838266050244810529,11419337376151301435790778450793135765647398699,8609100449260601364387431118217315268204861239,2416739461273719729719708129081,696982703330749425451641064552421783803749,221259253295808386007865232,2535534550296548722723575601041,6277847118768348289079051762481768961538672569791035119574,70709687914725287896544914909323883232724033887938788915877847,5665004582732921550186603573237286253338597337,3783299521305122776650426030043,5442013464301227563433993512403014267075598308,33832019963129021637347908612823015,696973397598874853084529533250610395650025,309522645683363088960821227,2268123783561317981368851503084,23041778061239888141703923252991982,1328614575402279012297484686335626452801519,93547479220144619567970014997975627729241774888953,149553809368486052610671072525640407039]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 872185787559083121336331083291231575553257030377864745822970699001910001784128548863345372747486358129569311673817594808232591342048359806226761478389498200125893423095109699138466460812468714995473280510601226950345698992559750374648889259070915810803395310059522242397166030622573176340366135265971922104489409375854873919974285660515645086069465528758448227465162734516755297869269685509022579063431191477304770158006249702102305382765671586924353137130692664718953453368244817897320684048161212318240216148649013816939294335841680392016012431762592843498606846370426865595300944034580218650178537401163510740731872249205928487889383670556800681835466918730829128795604335517224473782339080822807771058456838148746393067143853273748432230472760572132215474892109250485603578764849527609232893546525463148651104061163431664101771505975422539186606517316190505884003178613326862323077035612297799478883887919583503181593712052269774483226465412053771368131948247173868250928899935777180754672800129246006591769910883550838290775035474104063837088512175644244111200874956055664740323180404873422202187267867314152557282052141526569818782066101995116585716274765337523029795734760840764678242556174782279940861649083421820865809797311603363309136075257580669180241797307496802645549973367586457115574886759934370679179721932421615831333651042395971295920855883867827909849661989500831629401066897057283579283222794490043841407678349821500180922029230392466343852407424767331121330927093961722829242441125978655439240993809875092742242069609309125968257043535196846563569991217659427564054485603014642821469815573772454536158653555801616811121457917862108204581802337971224298647226097592776832580411248492081753685866741144922755683821032122835561530524885948451338801933783684804509178117098977343738239909068882006566974507510035561310929742410457692398184962712831315791041465202804099728017012802435730015238559756896899615433879848317221246904198546327611643330220978561796757010351561290879808018995649613615252985434637619241108347978675464330756338589997335239262894814855962133729912690434030215739285312192388764382988597290563744376203456712189908155942995256172852743880445082729405719676490855775150879478316176327217697497670234438743195717016405763197203495930759030779428725648111280048583057732342424223109530815523059017820614277104008051260713854549765498757325932294711204771897249856777434467791377008725171937944968508676426074127259418829360878459207987583494149546804178969505851101021841104928854814558225748252906164822056789702278048885837394518904490595612630129718158691231346059940576278668200093022157519181120571658946953758089654928708670540851565724121575945829784267943144850945037276833329539469801686912516900999692135859230273058487685753332297868368738616547807057863774461022586714319514254288460284901098433988373192093934346466162184327253662013902534160116818271026471539356072124795117694945364966215823661531757194313136103550304272643122277106966861446443325228388149573283150946057843447823339689355457745357823426462669580165283199907657915819895001398853106946145182268766737775594772659787692044957442086152658337938391434271376724681202181973521598761610066525137078392126963900922574020566049942659434455232752850492016820651541006221219169666169177688496445409625471631222477740611993263399439194526118314976)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1012799968594435697767403782395544558835716,170161874024088945789219328237215914097,170161874024088945641483228468768184465,1257893376615039324939317614741,217629670166245306378131623,538820583309612547004583259573112522141830186875656360,766335469140301067497707299864366069686912775936710962,11329998275098845255014311244633284101275261238,309522350517465499452086583,664272391165903886100738620193052010518842,152879475506377609706564698243929348414,37634672962157171808576,2981070844629613927751095818563,6277862089297135973633269565404298934756040851560079169869,766318296317640132252475724857708578684826053248457189,61149518437970387446862592061469235686,19797741476890780271250157168892391,766318296317640132252475625818878215673702404765161969,315254081760199903201798055609697553569119055435754843168421869385182413675684228980032893299432668129781437324466687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 266300036588313179314793346331106747009180360658020307065442164795399114393608822799284761272504127314425795936853891790464085685762128302164693202204564490827248188609112970489805433235087178380781683792163876045876096672203971649769486410097382626341368327219918187573411912799319236715324920522758363211674466536432739936337792089397553133807448918153528632587802071243637087297978195955567202201848111885236154579633618876455909575651681244047757616911510442571550529712011478307690768007986295426358839846347562731112066798728921505041251379674815076090468233102206415226491765922473313716403646607428432478747653489869472651760934439629096604925846657265043856543370223438778842533057285680744959751802872241046477353111805828158855325874097375185234657959396594188488912112430505268732334198189734054068324521576999471342669568024279783019492974268019228782870667343312124250425585153135382543674323565693131091803803293609314563263003171446899619204977619201229115433737146185264969742012451779154820555606186706391244168035862795273151400745218562155391117630167151505632670095994295713123492198162346434673899123295357799645528912981414868493231278903384179743093700593558941871347013094375773613657945736752799925663477415641672994745268923541785304930952069634376669105005152481229235036667343257963717477088963221725208474629831827256310140357489364570763194820689975200700574900036181258077178361414052809289070468236383194489832273565397565043269169272020557267495173528670013670929314434798017716039322138806452515661105200506927541091323462688184953825166498380584105175407088897170761004955197051777260362430601159045628698359719255159452763027552845462854839896126528280531256525059123292588847305752521057136283025413900275658308386305295785248724792852474963383877721126258677808244476929504558008488175284142450163627856849754008795648936329284920750067954200054101225129304812147653163711134663285564813348747818876151368138318409040419829489557267617508569305307399572707484608156688545897191067691475313288887401026983829888636386199561924817649526745651458189635010437493862243275720694155297807336618182855033629667457674968248798858975167468047249621743221110639845529275233473301216575661595575727378952211418538777390315610434644558700396064965105051727904736079942954683073705367721475037504337399491454791806446666150230762168739817937836216957363861184001000484545380521117385934109736337719723033715815634119792806387605635023109181681909852850573922048852824122600556045905378395869706153302495060788445163893591514254796801468880374272142502041456005498523195107133072619165496133637009876765942474592116589598311698407119963130232482106300970235457151865459841161494793114289913799947766678092631012933360295037192678565015334786612122982526548401330901128504400956154)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93544713905961930206601028542343009621838575082015,1241493646080764595533048503130544547863074,373638685084762028160039408571949365551734292339555595814656083052888625420839,2535607093520453959427827046952,305893801954967175353211434,10421538441719040612388050029858603770456521618486660831792,3486185447329408450459689589297,20771693316158431666702034275015222,309522350373323932762282556,93546855033425898889264258185913814849628042566205,1306833179064289443910019248958846409513534,24340010744287881575528233358891584,276877220794718876200475202,3723878398533656513543022615107,34805882676760835217206694120430151,3723878398533818643129607952968,379619974628471217819818569,404842535946043484620952149593732753543345690462790570726273981005,1350402616338675437877422097699664854391377,11240904201946239534567874542024647284098210388,355440572648317116497336917,1434214584138868703318294862345917276758953016400659828585710823383211669276042746675711482457,383168100681519850050100724655469582035296243514382958,3525789855851890149130914536048,29856974723799454148540266781776498,197400175209253154515704488907918056056,19797890041791246993900453969009274,23285474029140240721545706242742910,19960278077684647973487274431748735,28558900509164714061609924083751553,2971186667128732985183248456323,598938176717083698697919056325898242923141,308304569089632041884654214,309522645737386494085798535,279289906697023172663286409,2287946543324916370087401495184,3723878399419406447471489751697,2495990595001978371718526409363,4103816290599479792122311665905450514641459863,309518217960358054099688089,259947536305046874896702106,11419364608712461316816884178551500286193179301,2535573241531253205581731502759,309522350283232149005572776,2357317124706043036788117150377,2416734624242149623488997399213,93546854799279060629362688513876461803875839122100,20771574454571847336571547723537077,27585225986601521151314490605476534,16772011610451488073078474793501454906436491960,295012731564574960190134970,3723869934872201469844639750843,93547479546820344272315463958321647342976631446205,10705577402895227160731591010455816076720216766,19960000754931576289883107172817602,1881890119114936042180897512131,379621450331966111025306311,16227839283601984474180138303101648,51428098936341892091532329368122639259133862650492268100098809,3451190793743317436644980296703487431166591502351436092122018528795391,1285058431381505593897021177655572534270729,28272977267301225440129610325837405880322031359816269845594923530448182045,10884010593053783795468968979716824006261349161,3451289535869347078976691933478732971264729423689575615460002036620098,6277679483434107963412281138034348676587248092654305975159,766331450010782071966984543160742769052876130255018922,421287938689369804277951750826100260358863512469189576099001441205,51427216218910353339549914959748183236475201034431951728450549,51428270734488472115602527660942083503877290544634623325281276,128285106602046183919878979927203650559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 227030509468992497881947011555016377482303973071080172002641238813923440456321070969936696743507558653772377293774669851897132827058161042267542214120163332003349751629983005735687363394702125763954023055945501973670042770162253514352701324502848441217915770436706776978003987229412823064436322262565749578145794914115741312840166453803326581371122615092814094879621206024998878800118086739736958850436958743406765124578484123881404042029087805877721495761307867042818125747973016077245347127398399110053672927048968939842710626914598060561735232089390173276450116971742536762361830159907635113900667130794281871405707775762017598156680839309017734611697350976135183844367572130758457383764693866303607438983997727033645104591215861529797396800058272815981846465662951371445866386390095571104618904421027332154938452725455503977679988901969463938637576841093994303996438237949299291618701677095488734842637076953972865411405357236092418821379329944961656825105810928903869131964082067073584024072259637912996848274526021126495113455618260549406564388158227075181450649051794855178836622100608407145951583421007080798854456669607116061868688933062306074604814609137055290743453347660143865555338958881929880529814713821102629419010099339071852642303566739723662327727283322304602702795603184674845282025936659362816729776867966350145131640202381260213754553203701499884962396690519908127657218714936619693059311081242064967843149757286077937426343332755608566849289431626322035530603466331470962033703248214278652131048440854557694525856822742480272379799982248467743029463251348310534082151745824965958904252250285430992308306861443904206444079087010110855547549028160189348206111716139404335010967874959741428495034991013705011739438309165375920692199457968759259068176078944159098250055446403080842299033564164824414144670714729819819559921910961071562675226794044225961629355523464869951820191609317423450336600604833615373952629949666460821199796113811901611522942247181702180278180128448470975875231836644491982467116656079877871971274354100746883546604769211175367565105820876599169914104500772645490615518486716108144778910387068865321841331002010471172522960822026445402185914933512264416765600291454038982934931104743745052998591411086683896302110496164772618296985952166377750325332257969611332612627859820290139628477523145778640102260400932273613852732569236828425106213086889109665086956065343232477451638156161473631373331461875677292743646761813148398192169164990127802879479339846696487729361270310251155210527982164297018176316921776740860212406819806104547816053321389294415571671054733420719445716581588159534493445298845407557067183031262721363488026563822821241373929137173115858380169160466936848674606441038090467932673796236874300534689407915060942494400111544144945795249361170660145229324767185796421201202144304080179300868194737913358422543965829092629212962311400941575201811661277754245829016418968054137692669703903227768825159780650562857354532616950666707562768728344861)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30587081986747170110593847872363626,766318296317640132252475724857708578684966790736813403,10421547426300356104113739687011112893806384953331968777564,2693854246192123169167184010603,1393964740505859531346040520949152707550575,421299991999854773418370338883419715476096697393764185121236622758,3109858921119466405711731137959,3109858920971676286937010707881,80808811946,30107896884559181421999,290168320431994189867556272,34535655960183508999601,304677201370999989695061426,475134411356838901529583031,479970114635297418228407736,282916093842033504995941819,718433657341229006252392578094135718012618667355184572,35422018535405177445821,160191284663678515975019053803954937278,4050757427734017686340945747391,479970114761437799071751616,86239034614556544972368269259655918724974080597441,19797741476888418943878138688871875,404842535946043484620952149593732753543345689577202726779156340165,163510703383652418382148109888631774662,152878501950716634426276249187449970119,3109777922941762106782305295816,2535592584786602442682270522825,93547434880005701485370220384912311355811778960844,5442040692207817740204392500713620205674470861,1393958759223435822679073894143108028833232,14604345177679506323814398453489105,493268299551892628330651090,479970115536131707408883155,470298708979214674011233748,478761189788583469438868949,470298709051281065215925718,475134412329739581914750423,119639120253694075939136567565498097112,14604384811106233513545798992403929,119638795695526335664981796457906740698,119640824184120654511830176707556908508,119637822040838621346220003854601297373,2416734624242149630103517404639,64475022336393367392896024818330770913,85080896363045947382709650666074054116,3109777922941762106782305394149,18256080243967151354423285003197926,3733773453414660228882807430631,2535607095586705468466754133481,356659681935439531588853226,3922011667781435754128893976044,6277838133821657393465154327672728411220190897777415724526,696962762638974773157689732799422651571696,309513494891214673652784625,11419359170173520315364282751911953075575102965,766340952447552262937507690949463360070620035518209535]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 43382458511046680695121685729195191479686878870753293293850377540526071083192516555028587083828578729253119233671065311570643702177516695578437918841657886278852860106643242652836301591092275401142685376593359375000983240209122884822171302906547627705427658418243054879765958819350772756275350012632951217673547812390648229472757941924603121707124529333143118199205044533175650785720123805701039817941551685419304526851803810720228656230216272931614777344043213787381590394968644603748801944383044602878060114882708949531990211302977791778696322638005962746477450984983371340717727015937394079565324383457469510009580210928974699211873249532652591749309082668681571802248448649642775473941747914115751001197088201065985112403629506897039864291637388103643789956919542179038364243788137011930509048999290388390885827031237604994959994338078194876994115659717026106252513376841795443432667197936083096372578609653297368985788644684047995218030770737447451713013320638454204961938053728267240465689946308875031095950231973195140592137173275760630318772086166870736501265071722926541952746193763523805886376979797712959081747188988529900011849993076857610842569370216616425299844774523363658412176819212949414977310521540467538005545218196696262953892184826601244567977082218140183607733259395765863913777558698621381314725376811122467237729730650237760487352632675163124097421848716197006788630434280857891340219399200157977093952822348401814189647842736950173607630016842316259408576470955651205461300451687232936403364771751983366600491721519811208495150490372246759112357707544808045744436917233324422548977132923890193209860464352236579481081661113569592846981192268747987531253840040210295479686047523926882132860466684281537608997273265945324286570143103525041887394602767468647712420083448517600936161619353713568584718637807686344598545686369590550656411396973722848288112730820596232914604386518783850330400313940564033328445241652871804886351961745619886364160948094357419543617305462661080342920038808456117960800339762162255481428070433521861673317277667280638688838424615431236504909949439017081202488278064087250296196863305863473786107124144109672990534165270658217137961272746281081246018628112158313343641116377042657015979899279596038762914831819078038294347612845723649312939648183654902467363231686108044620880047588497181142338845510851127241893423048470626937615034707145120598174145955726848075879449002138326155581693318097812663141991960608872970891037005860849389863490623464359368746826185956271763942431009218005471001986855177803788269529525675705560485944588999964143209666615316897519544500808145246404950692019200096121369701773817059044301850277501944879187255087639578635781932227201509242723456413516870699637538785998789223601600050787745524266607204781048647143199668984637130475262107152975508711364540147513615006641490410279753130093556737657109837171333882262074398734600755998269761615449671041443190189650216286639459330226208361172016170334772295168850503593632890782648781836)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93547479546820344272315463958469401443922336980480,85080896402679372780652826090961935875,15701118584508093148727283308796911353685089796,1481069051069654972001801924571991817100807,231605493615372340764636599014153852365150452893543300428348120629240887025163,15543011324999101672378186156013308720403623389399855165176942360371773313249945624076,766340586537099272012261851639678800284382245254766097,11419370019986244439633627348383473560346730002,295012731564574978445975060,1339506269924288863881834589649501261798933,37340443892466804989463,279812878904908067903166835543838957082,81087938364829725631864089626882383387,1017738592854186270763615223290168239119514446592384542,19136309829371050397072235505180431102298070560,2535602258554342601146195549736,2535592584787070889605378645546,20771574415884301980857246349401643,33945864616759575322156,2387027691404276323179166309933,454573966659204268369419823,379611415068972046080712240,1050915582103972647467635834887145216450098,1393962082049719412339310360536796890799667,1393965406336970375587850928945305501703732,22068380863841420268078161786576438,28272154982345256440995684436735480735895287458175278870542493182055587383,84415876746694950045612314105944186424,164842852383184686497463024529152024121,664311607286418147382338440656557207494202,175075022477889246010534040813710605073114381884846170481654153245020955722173186044632635,156867727846904408840717657774124080701,1383056430065777008668739147577054138605126,109625290238385477457649492281969434623558860054090,128285918066809520946887028202214563404,73112570400034631041100810131044081229,5174360963117194438887455758878790776087780945,170161386622325797869040726342818668118,4326823742584786023537666192282773117016514146,84415876746694950044855696171990294115,10304662544862787635142154567589477,327645461363854142215429734,13203641920893782702312004390577990345501220459,3783299521305122719464814517869,93547479546858227838132517151551929400740818853488,6277865082451775402012981519172939492211380549930490175345,288967659528444883213361011,5040556491926010680226363051236885457994817396,20771713137706170122264551913824117,9817805478960702360943495173939097,3451292827881547365947470144538626589260679594815404420055876571537332,51428270755440559588356569836656324764036517968911225798303678,3451292827881547365947470144527735557892363841489420079600109844340722,1897368297558093295452522953265723125241652244076932410571802747378413738325221370,123350977251297813227272489513859511712845852475504440895980738990929530175014000767148031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 43689733993285624403480916362716259685530708007162637870742183969137515843383322076500778217277989752649825704111556540606676681657199410372166297537945548118549032017729023553683542302973021217290986656316930884085249232822127212709244478165514333093786945071057994268624447754240501486766666185645540331063633874945979563374663559289186315082607899381967036311756661800645569876449553924103194744661680819318886499166059816899005901412397210049124790007846454222377914574165370514303344332360524994260237450567503881609780642843681625369455030048112488115481249971667655826558241258330395495459081185011079442434398684248533844073828841284685944574499192388742000898151819038607803150602094196542043957254862217252882857045679973722016643398611820646239619079900327850044481980555957893772070532801956875683414815921407015157380010427131739320994336240588956315640509100118392061379841501517848342994296940655810739291255979360936698083620733855555237639955475841235897478566316333442278412877960375575648815516010056953477145398858704177928258559093230010266534331881200679432685361656935177099672310686726152901265177303863275467179421014355660063503007705866493855192120944162175604067346407886078765027680681302777655601559916188864362149089811257144315842050364513308361108889610255211361786704974540403336861270231879891620082253466187642782146598473077270722636805882732737162495062015668981570453663003392023265240429187822243677528074692597210194645708546851331909541002596443961013644420892026736336715632751432984985476682521732154526579392036659677746533270339184574040449243781001867112912117941651940425785190473432802368542008816748500666611960684314519151391661894046929202339767540181707248970036710892104679532697522518805766670421345079693523591269353450353254948181099491890473014845188961614785167441054375971449882640158255913198090987920845450590949884764213752443966540032491393247599352950016270624123898871147420653887337527667346160324845339562575603295282748688914129327853985535505203285763404340153492625398336985220633227588442939774903662593704914062945194355513130506960710642702498689361307525663397279735244383104067930426491421551655281058083994501174401735485650600349903264942034857845388602166238164893640664872157301692617240112048939309818585792828865058123101262106656229628744350168546187253579874216005749125781218581040048130492900277853905341256188939448589419489078851169302545256283863580499283270550824177230006676404359141733952599012694510018902094417856236437480537894394127045823025652986117718052925799810627930395680543564877894324759956564153545694299969157407649130493675373284629186168801997017341027679980044822204634519247528289948045574968065153952763977092170259915965722867281775442429283871421435136654970747763873205592635892246457938613396138739975721194575126490246666206869358347168049687280552739542599088064961944645448253960083873860330081455888938704472264428204354463560715851454279161247721800497596466792)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93547479546820344515734093390747390002775423623503,766318296317640132252475625818873935975023111625253238,6277859074216938642900512455364123833002635082744815067568,2466258271770738380366660903345,664308948830040337840336183052037637939636,980118236048632305016067396306470123250116,6277859090293635075837580498415151317291645599935093973463,51428221535985161362640998034343189655344884947942007702462944,84415795418963151149918903067333927393,620391377355021546715451839515066236508795248467368704255740912111,9220259514070126027139886631964481844342529891636449026557,1897362868478518871596718065825454579112187815733413621042673206047872239818023423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11549168409195708247688130346772495901645787305900572593699953640493600962577879359607212017740704709435741135727470847440045506081645154860446847334472408053788078606487239805901053431426678108363263213900057415805451644304515529334040553127496978808771559536703149239162872432350181070351876158847866896412892898465202770862704791590163409768091277765008532756892743273595497692567360505294016476945596909857065303909223490853552391984640469704899137049385568922998758401475608209083866812701468421129162103666007211934215188855069368316512535470205566233097271600830645490727094913339342690285589782954338906685753717283543880986385765022394925708709050073239229024222731060317204212216235792705613733399283639819270659857481860499017372967055162703208196959261659651645653264316619495423161138700728213044169623928412326198446608156878391806606933845036305238570227678953948883938182279146030948260003725406076112177333918782900048296050318726634504060813416181928600977123879409212305696126314438452614349502628397272589945922791884626791227046568774304933831945855060540115131704676275566182494796061788773344575692109644683916237350377140104379121018840183688214652824934540374751756169684895779869624525489622604024654995660009147839925785653448918721247715472991966125394604359595301426148306566435956342759161225799260196026118385111599364964294582146338583637582249103611749246874254691601421083954856554556326343606195350733587675350356119776647830342783589148913452164742863749656014245097658166094100258522683130918362185884204305263922659422364953093060645059053904677176957442913751533619098502516494549094439854516361713682282746556849484999117586197476415944974979693557615867552501923240502334213872650451892960449611256998915765718462334398616799175539106749839053007387684753942089767612398833412645151119231109509260249028905983524878271833897410269621048266571935277952879957771231137289794908065820073554699239884002459147905872147472924326652308134246730280400133758203508623782732700018563848201802924280999514745051269699455729059940740392827432777718785114899577105217463941870154249003362785345381406362133518088686368364544556500498595270599884539679509137775613554070984302199767197321617464539195240771556926252836200130084648438374939531307693295338295601576382764089396443706565874610277593796680895630628135509736364462111604998059666939219029609657102376547584400633473085139208164057350025866652984224403818792802321734432470316359661174327180818909810924249777841745481987655394369764525587168716904555623237047488058908813762281684661757970308642829041274552316119929843997168755203587568025154601403857474995290057523661787707293922609449179264708345709757727011412361994337663493081137818442345304879378005412197619467003006297852189)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766340219020622392932191461836440897295000144333677186,170161711725198035171095769849479668685,766340221161515712056699635817729022217764724071113712,127329866617878891283880739103086047699325485210506781218375613082470279310514746293658623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 305871408564259896959111340267094905808950214472724705868419528688472232017305547811533001611456831149233678502333720182535915744626662158903171835142577889856894514610047002113999074591513546605658609137605732636141124551093802585368335525882663961135133182564487407865998389628666979951637403325308280160102464401900802225276986562796791965190319411982163924505799090901863002209657835477300109660175855568948543974565229928097351998647109977601465549452839341878895062312632420460946895230080000518518295796101717554937694654122741550937564136073385029942055242221723852507012673330334571162518844985961345599282513827317636012549009146902988842487333728200758767942323387655302692423979988156166652065744549313638315572479828784312192936210891533070826948286038077299000514096809182157994739394063785460892059528639220726910235511171687730136419179030109243966332340913859182956275958897710246056235816232001232762777974180392275661981121586862977816073661930512663110783036653758143872873638078595672715789596086837587029008310401042928075846613494656284490499953156535954036065398819796326954035925205587990550949474091464244102702277614668539206163992137301828489515658869228490040006247455490924086689379824799207680272447262281837360234713777893242081403324567418398850910013295992830137883236472058762840018945945930528721899288779187313865690593819595124267276232369532758675809608972902496462035407740166650329000400022398160619759362700293448003067711558154990827638406365136943524878070389727092720128784803247458560769187174364758948526197336509775128642395480292430654049520153973674345068817524391595630035668577219703765151672084992813728699941095340085640738444817939593961991537779754622409390968493992250545760002520396919237125726524774739941335321344258582532392756020913969793489911725653880292067572520100387495103839899938653406567868505697217594856684142630159328516056561950217937922863275689863490086124323848930062761283241734452869134997708796691379111560214279679948402748533402127708488729428230919799529562258880004307938155771656250904311985220902517928864293144489780511022150847376579854325816182771292819108714740521108525955789539655322108360506195305493642406559051466502683369842126842194686925990435916880682494273347353352604903938144773648081938562217120574661155568601461439930148055576688508778552509867663506698889068773999893478959410449121780651783918921004545591727746248914059611870539698048627298541894133596769207026284454147897354138220129281820814381782242415051685374881334080761067420613235430182762449535126570077099171821931304496187682903497613306261224641548071801722174990467694894588137538191959984384700761016767779647207752145144147860714516165385834527718214203809078147798317079989629)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547390017165819449730403056206164220581072250323,75532365939264300005245472550880758489797747157269522894595543,93546141175432707649422148489968956601479921575395,20771604168764290551527236701267442,11419293829315528031155346547630406889593513460,421299990822790441882755055899333495039206935541511129452077688319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 32916665008181344228722732983070665248260237411065709660165182258646038355284240033713333314984648044640989669199112581989137863056812268343444530372999531316694811850006464872691782633239789083988714140128335802845076197522842166367620450107421838273647861901689236119034179403881267856281542910560345459369398297664102467117506461123933117036432849193053237936855988474886183700369848100905697065919670004770992919377618412625005894752462024782018777764115789204112068652312126000536350164436536721975976390954020392942682687674404972379440336742523906187394306075614482446237972231373372233378772478314509210750285776312411161388978911243470626030758985928900231708657954036952500394544190984972394019398831582968879589620221588507841193760370815316433831350297794689153583024860804329653473312072620731590508565594903264871228969474385122947988582531898770169394381278355295125867752831517660121544582575568656985235816512150165159677731431895163786828838589593531201772029898566571375529600312112585543298262061710385500632168882888164892819800157291999494521731231653603087724130628681003810343791975024922349312718621912652891014836438356184460005726332084217859400826078301242135175335757213701589979974177944619324595759031078688294102932530585000315539056641307757915054293399643571752127852053404156217682904302618386128075044223392705504368551169892148560117830430071270478605920887128201512512619213605604339447834243855244824909982895847703271966470266585671443939795180540673974140098936127933301280172232381962324080672358683171002563344154662986329910141696010333027255285933622263715006343410648194149215094193300920094287508342639231264428581903136350192029591473838962501569295871679460961795901258610815648718798111399569334631275228008758156230631838162119212758430323733014705423328384951892059134744784858120353126900646075613763093683304865958983757339229602717567957588125496341001401911034339930226786597156372699207288049167517453900711810761428118501416294120463690833474371202584987788664528994012838777170708517739896314555673562807844531856665485488564186449774002716257601694032683790696326972638492857107974484944344931433941685621381312956295758047215668247225000720296985365951194406788357114449455275360569664103840626362868224722095688111119863072057190819943654206868452024978547712899530756202236953725056110111265645551725065003297845258708343331260660046346580828829742593345749173146885467902671192590612435064447397981465874952858118874294595908324289272267560356491189909924737907028531274348189551736400179618342509901911056550724055251300057481379661277309028445961200643865948126322127491918459586500963076957837090386513850892816240373987666696915001261028021061367469118095089380604995843521343279404)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93547390017165819449730403056649462598476032812999,93547390322061478910301465586218324533696234170349,3451289534462025654152648807973931218367303152938247353345062816851967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 34100333493514877038289815386476844992827250919459453777156432328044427068245321163817561403520893772131770322974483583835336754773086001091101915731653452289963049233588507578892408064623980996265520628650431157552203853543438805643516612905264086522199038514756984550278028943484783478967729094620991548102994309121492141593210998131904926908194344994903975358945134480502677222595915401782089489447313204195758299545684267651862784666727364718524228494717510403357775598627375160792261705915977536400256135691402636371335072531303050525320589842879689638980974934847648757947331028643229424654044251771208546221421324117270204765357426585721861042351721805946592276270409204936270205472042167358240973638207798053902767459874202199979851455249246774082324919433757695439395705967212050321418572093440862016552945500753127284757915015625644892667913378580393696413916397480824729497274839338428155718968588513451589860687243606361558146326585144584561024008327514969379440933998936012026315094784527100625376546805859600917378233651218503701559720034619407828841650652892361812980912857999311935903538207105439872661811296259588890756934417274736001657834704173029032961877834353834351431094278152812854205990801646462798404657863095005699144109206504699730593128843820798222376976696222684031016915469959738544508550224012505244902382037030540376694165683998205474447859040450542611193618806003729875098182490673629760753386273983739828049734566980956713471313661486455784746052424453264954087768252180682813898279213557950681902692553408361953770403622403579716664705264544298864711032624410807621054353781311158361065067240260779861501046897644495859192283816985206525136597741779197878661348318621058553243591576599361567606168318850618820220896529487658519022024927687409606660209969941066161646072441755092434288551700120309043981064485424127037488577988874841883523286313876653783462110635379322466691911783244611424795570003293769119045812076356114572671454431870946871682815273346641939868326884859311819152421085362181802801060130750200313869306619988991637346893019565001383996818683573050839852199320887581059715936122177067772465424079762708904346452060877386736633429918552087966349491112507979909139827099883363878625392649501132329378010676007629305067649771825408652460444219496157829569913873920793999128756911611017021677798953211306845551307881691723798332778199209653895060459846877616879147785257598034284130063787666943791486870070722620290121864951758899014737509444109238430890953101857985551695993644189796169551134551687591043093805361366250363559759599154153802509054355491432996336961845613549448519668401067845771687846742309946946994564312018320735623990024577248383381598457302706543328657209105445700362633542330509122901836)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421299991999758990985430762692130275679602435661407143226009331712,13471131049983217709727640095388244844913141766,3451289531247830695793860166813104303751947367988630317649171382708483,51428221679671234673399443625239276810763489366846852079987070,93547390234949192978541218939594425031163572038096,83766059491402316568748038343327899198882094866654470079064534,114023027607333891416246125160294903629800937292162824789348946564821496558390721832125337620928342527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 33660143183596852790220076997777011595414637811475752334002034481518530522934450017294422142240753701182778539250561855487643936061909868718897747384322826184013366156598864293777309551642300396275215847676379645877167071904782040276853833062119412518017544029247248378183796576569933429258702295796049895538107346040721663923413015082009403290632403021963927712864429425135143229356316131342887390044440142204157484581923041559317022501998830234876529312734681162659229083985567288359695673503480518127212862613160732586234833382668161242279422218356267546254898642051350931884469528408812969701444529296886123570382393776205299374345836076756971370131872521650098278537539302530260198740800439954697351688936577829414190086846266383120200092403607994743471068099262825797294631537421399679915765837302963733403573743153288072336036024814644944430274882994037106236133619488846023809188454564131994056829829599369636332164600189744400816248537604877720087945329531829894225886863408398419394855764898728635666249980630491327003673404423268138623125358639829743654246027640439015693734797322377751405072078512048169739189851868345378775388400547757624020406539965979090783369154444896722719922298448734548548507559991026752721247706539579820080378975686991334904916292095480031506976272287023089306523570318378027837018308519875673149840216484148790595253966817181434836398042854727976538104462608245194019176201526079127684523016376557935358883908088484104733633095628371451672660693862272678760915489580468035097308939269194709058908864334197633426277724093987759581882395964790851779554710802991294655291573129675725513732582154013390550073181433840591478829626422421767088661537345236751508329140738691537896642449755448969382971304048693402725919545261264178961249223305260800949570252102108221980607872149230914725218566571661315099686351982666755009082240700282830471247163589029065935495097099149610201323368035764453419699059907937355700567664408596558543280280359332130378130548434847619984625866747221222195783124326597754169871424529251072198294947622784304436266329103227371935103309147763482021552396862936536557929735480952076997642168900442216653564953077407867730313396492696017692604838632496375904873242451117752056441765448671456822512671198831239607101315655616325117305587991601517216691247789404256959640549523967579701380001209479943354060844741060882809272140633216016575744588945681419695796801921629607161968445309169551296838916617936164608293702782373542108140638270848086212507372014329666194721991443187501938101644313016859525129244546919843623807050092087663566207825856222697456521598134401639953386480806184633332469482816009071210574597014834924649610577136112483416670521588023351075556275037562813712404064766845)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3793201822657206198681327282976,1383067061618083694564266602519063455247140,93547390120614317693105895215900556934089452989319,766340221116914221659638389534657586176930532952550296,766340221116914221659638389534657585672369043132689342,766340220046478452130168478740943108585247690845629421,127330109533005337329511603154728998131897920356215980202589323895306864079605675802012671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10761960504952257916313593629237114533343511106637677271107645914962786103123839846244111773485345351706964889130027861957585425272367315931792337467979942985367181779519531011151359601777346312277824826214698994326238931337461586591289807164243411941515799194487071512291097616675438942826363706991617844008327566428579416038677912893376112655786441408041488434953479603994751447249127278344374116540652207652254471119436603982729962237350484626439765779630168274858660276542278509567888149394205139042771581848859203423481090527536750623117425902852666999669290822160375659866456894649369578507087393541157765379918226795266846236226661344795276159633663331737079643229302594273327762342715108285055258746662047636757483164854100177836188654885435278114397788581364524688760691621286622795091167366874700870824689322224841617149307207350196715820601565128040883709563545481900702102174670385371494384760936339254640739970630193611128913634917849453000893398998236117675780383462224509413712411696411112051307138678876024182828045339473994863739607133502221383769589938407426621492120138887393567068876392789552960620627853933625466978076378906250062444823148117664918637667212472028892338507416993813094706321258770740886299174700165030909628278794359676107109272351780778714365312608435148142693728666066793188696405713347284045117256628032263297963078377894725611659857345044818432926237597231994633253038640026211094039715454023582877387348882887623211577529394441207871701542342218622515092789782457556070865535851707374942185326190287344968004939092799019995201011261856164842527722649288699855661420013380713384184332573171167080054018756644825661800042853163914339101362506838842795794084382841695834572101154906599080376207784193454051742257606120545069386161071359406165857784669189396538830960842715855013202488548530011422852092937366571487653746402443337937188252915327629167566146777627577141759925664745976744027327562842574582013546387644513060486462119908822611364994686673958610578502874210419413433654032320697963509788628980705320906868128892210402399371907410525317850423863213832245474894808775953244531874160100062906256980402591177166639183612976027293015188667741843571787727560067436768790813352152063739241342267127931256776866642755794381337858586706137824123181352373724616774853585658563361537951012933948798378190071708893263418159382189209634943143055074972586540855777451277996638056544971183139944961581702899684313602296049845197642470493187784267661792656218172822079394208372743165940446536652999401166708847463887042601839651196744730922951035607696474317737963754808049016833252135781591128144962839229142352114376178792756845197785145246320662383742753030801609117391713870214734202206688909924278089827641057981035355194136)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1393924860745101127126828207237152565013581]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 78 s14 11264 (Replay.Compact.unpack 78 11264 11956938186947399097880359299399223597255085353183206272252906791915358608886310722147030666887544104059789916864185475334443431859780146762769562085874057127301589861640440040860668517416779785013733096829006104794228701173459919301698876480813575890465986333518294538518427976808208312441405637238424932831695875778913933017292548373798490523172909224618542131383782643597623864033200898316227054899447135210500)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437021698370959158215435645603259116700090490423795586695168 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11341
  rw [show get s15 11341 = 115792089237316195437021698370959158215435645603259116700090490423795586695168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437021698370959158215435645603259116700090490423795586695168 : Nat).testBit i → i=45 ∨ i=52 ∨ i=124 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437021698370959158215435645603259116700090490423795586695168 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437021698370959158215435645603259116700090490423795586695168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437021698370959158215435645603259116700090490423795586695168 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=124 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
