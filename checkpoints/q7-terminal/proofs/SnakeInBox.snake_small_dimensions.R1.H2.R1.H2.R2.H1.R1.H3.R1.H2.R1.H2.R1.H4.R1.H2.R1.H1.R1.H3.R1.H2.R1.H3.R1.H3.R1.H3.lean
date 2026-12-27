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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468)))) (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 45631276212227) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47830836387863))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 119307817394327) (leaf 119307280490633))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 32437673615379) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 88521357582479)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793625))) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 8264866511433774596240)))) (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 55528357404677) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 56627600613411))) (.fork (.fork (leaf 56628540153895) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 129204361715875)))) (.fork (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 61026184060943))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 131403519221931) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695688721) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 91882494649641645491159056) (leaf 97318524526737)) (.fork (leaf 106114751783081) (leaf 97318524493969))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 132503030849681) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (leaf 133602945163411) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 66524279136281) (leaf 66524279021593)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (leaf 33539064438813) (.fork (leaf 106115557138605) (leaf 139101174472885)))) (.fork (.fork (leaf 1564735) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 106115691421873) (leaf 106115557105825)) (.fork (leaf 9445602264933327044768) (leaf 1613893))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5839069255) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453641)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62127843418185) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966672))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 117112149942421) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769429))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526963769369) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555816989))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398294557) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (leaf 51132995575837) (.fork (leaf 123709890978005) (leaf 139103053766869)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025113761)))) (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738601) (leaf 66528037642281)) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 9150666052578913616040))) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))) (.fork (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 59930565189677))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 70926084202601)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 64329148571733))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827243696187) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 9445872513900345131228) (leaf 2089087))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926621089889))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326217) (.fork (leaf 3162383) (leaf 3457297))) (.fork (leaf 3358995) (.fork (leaf 3211543) (leaf 3326231)))) (.fork (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3408169)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3408175))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3178801))) (.fork (leaf 3359031) (.fork (leaf 3522871) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))))) (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3260743))) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3391821) (leaf 3178833))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3211615))) (.fork (leaf 3277151) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 10201686040))) (.fork (leaf 10604339230) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 85771570872336) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 123154966773776) (leaf 138548129792016)) (.fork (leaf 116558433779736) (leaf 138548666662936))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155772080156) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (leaf 138549069316126) (.fork (leaf 95668786282536) (leaf 125355600674856)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 138550143057966) (leaf 125356808634426)) (.fork (leaf 138550948364346) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 16913129596) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.sepC 7 (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 23 0 (by decide))⟩⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 37 1 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151735020720138,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,182525104853013,332092513292310,340888606314519,340889143185432,393666775060505,367281180872730,376077273894939,376077810765852,499223113076765,23356280862,57720213536,62015180833,53959954466,62015639587,178140479787045,459649822396454,477242008440871,512426380529704,442056560644137,477244156055594,512428528144427,459649820430380,512430675628077,477242006474798,512426378563631,398961164933269543421546545,58794086450,63089053747,55033827380,63089512501,63086891062,34536232497912903700536,459650896138297,486040249208890,521224621297723,459650894303292,486039175204925,521223547293758,450852653797439,521227842523200,486039173369921,521223545458754,21745864772,25503961158,21206896712,208930563919945,477245766996042,490440443531339,543217001664588,477245765029965,490439906529358,472846644777039,543218612277328,490439904563281,543216462696530,490441517404243,486042931925076,490440980271189,490440978436182,552013629591639,34536448719079703908440,525629111111769,543221297156186,512434432610395,525628574109788,543222907768925,525628572143710,525630184984671,521231601340512,552018464051297,521231599505506,525629647851619,552019000922212,525629646016613,31947657318,33021399143,31409672296,31408623721,33021464682,31947067499,31946543212,31945494637,33020285039,26576785521,22281818226,66311590003,67385331828,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,266113224183939,266113223659652,257312835670149,547622564827270,547622564302983,547622563254408,556418657849481,556418656276618,538822176313483,538822175264908,538817880297613,279308438048910,266113761120399,266113760596112,266113759547537,279307900129426,560817778692243,547623101763732,547623101239445,547623100190870,560817240772760,560817239724185,543220758712474,543216463745179,279308972953756,560818852565149,556420268658846,556420268134559,560818315169952,560818314645665,4107749085576597667,379611858025047785011482789,3723878398533908715133967536295,35421856273850892062892,295012731564574974149791918,23909610725211147210929,2416152755,4026765493,6174249142,36780085432,38390698170,40538181820,44833149118,3490025664,4026896578,37853958340,38390829254,41612054728,45907022026,129757137703115,129756063437004,129756062912717,402469848453326,398071264547023,398071264022736,402469311058129,402469310533842,391706724319651455163306195,33650536567599693697237,394124871286943072905269462,33945864629959086248151,191337842970840,200133935993049,186939257491674,472847183614171,481643276636380,468448598135005,226526510551262,222127925072095,508035851194592,516831944216801,503637265715426,516831405248739,2357267556681259372349974155492,110874169573,37635807919851809476839,257527913381994995692802281,111947911402,102821105899,110876397804,114094936301,473913975381508598435877102,2476177510334555939557612818671,23041778044314926414897535674814705,2535534551182010454857556201714,22068380863841420033864592079065331,295012731600610359648588021,2060145022143449308805405741302,2139382855178826834701491671287,116241895672,2416735832577565334771339530493,291385511383846930658562303,278084965896596592349352195,31288614639056880046341,2387025268239992790898769662215,102823137545,116242747658,113023684875,110874038540,2436495720376259463441191375117,297423793991242605182685454,309521760167592166357209359,28042366043830084112657,229723062631056051436032274,2535609505025548435034754519317,478750269027835068952154390,2535534551181992440463342178584,3819501137640591642,2535592580064181918814509732124,2535609512110016986025940717855,295004909280271238586568994,308304126367774272855937316,2525627403204806843238224007461,2198811231504886504404969623846,113022505255,2535609513438380717716632736040,37783417958417406103850,309521760131528172886528299,2535592580064073812629827588398,2535592580064073830226040197423,470287788290532664729211185,20771653705709708188292620749050165,67797605706495997883648211980384342329,309522645683378482124132666,309522645683378482929439035,84567036221,3119739471842978618173023195454,2535602251470468586882500366657,2416744297419774144189433155906,1881890119114936044387171766595,24015571433298488652639064568369476,233350725533615477018628422,27009186215327559356743,105505788232,309521760077484981921517899,309521760077451992008266060,309522645521242299274334542,111948763471,37783526058004213338451,37192671763905632932181,2535592586410618522293267632470,309522645737421677652578647,2535534550296548722723844034904,2535602259293131203978389131609,284130628156466261864091994,25151445801896717317554086385226075,3525797111177821447951515521372,114095001949,102820712799,3723878399419406515654096589152,2357267556681259363553881133409,1881880445346907620353327534434,308304126367774272855413092,2357267557714277038278685790569,2436495720376259463441191571818,308303240906033336071000427,37634654943360616010093,1822452069906183584195434549614,114094805359,101209903472,2535609513438380711117683921265,309522645683349892941975922,295011697718145550341771635,309522645611314291016175988,2535609513438380717717438042485,36602664210315653419383,24339961175909654795021939850645881,25475914766626949163754738743677307,101212262780,23041728504950476403144989771960702,29856974740725743986936139547644287,3109780340941191454815375233408,70456386216624323759461067773664432516,111946928517,2535602259293131199580342620550,115170382215,2436495720376259463445487063432,3367340786149004507199608328587,30992789678531565930422283925426572,3783298311641415349487571767693,30992789678531565930457468298039695,479948568225676996370370961,297423793991242607867564435,70457359891139638563532955323616924054,115168022935,696982703006230821012279327862065770959256,84567101851,73112570400034631188710815710216786333,308312981777792938081489310,461828407164757958756635043,22716853402797709424417319644860837,3783299521304960605267365433768,114097164713,115168154027,3119720129029576518541408604589,2047375332365407694500056957029573159162286,2436488466673677722497690833327,2228543555769108040528473362864,3723877189608053071699988222385,101209379250,3723878398533908723922275439028,3723878398533908688737902825910,25475914766626949163759140548284855,3733780710070000138483015848376,22717170333583424735482398665904569,84566512059,30551285380639333683644,2436495720376259463445486866877,115169989054,3119739471842978618173022409151,295009779797257591102017985,30506011840789780536692826153062850,3367345621852282965716307153347,301050571432061101766021572,3109780340941191465814249509319,22717170333585490824875045145940424,111947452873,309521760167611944681116107,36749337333016075899342,295010370093037178250170832,257527470516024240295743953,114094019026,113020539347,2535602258997712979467032629716,2416716485041508486718147039701,1822468994867658184605565194710,24583548243775866126092999677252061,24015571418791378817272311907095007,24015403004543193405155310282772960,3109852876785534289526578057698,116241764835,23041728506159402222755220095013348,305893801864919384413311462,3819512132756869607,34831632655246777520617,89162305536274352924797421327751006197379145535981,111949287918,2436545287220325404174139560431,658865096222756303902391921652823510094321,2228553225847625515833628430835,30992789678531565876407674893996532,454574999821002989960434166,29856974723800339718409370964759031,379620269776376397172642296,304682955638110932312691193,2228553227175809090343743525370,2079974659022177254009924181230839613329915,76740021468321097799320764908218375399959066560547708820492799]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 664037713871915559535871791868269493735367578280335724888220219853555754539389691872244554065164979575690373999172301854923483037895264763475274988463159926568651779051991239412199992011388748290664476815673216074682113336838872602920236685097536287582021651224407444905728212762011210332700995580295578064845711201885473467266751809763553854636223880392133767575185462497736195154774393739641822200618674448830842741295433290929300444815632983659092172627981390446947030725302543307697179253568952475820681881854583806242595288265574070316855547645401873524624056618927476404504419725814163635614576206664558539273506124636452027674968130659127714010129498509063280425644330328067208781765937656393211623665419233517822804293198210009238933869919479866697299971593626908254151524490030000638693308556100103390236316130197600001159660107896395469940821525075077300826477516740587888746612690091193133601087442341176366687478842249606225781699293221205929064845452973571917610268297806369662913602915893305300692892969918769141687915460889583137537549971925405187993541074593912916783804218737029213442444060937034789020047143867516392830261892314314153017143939804342968802511517564213970479711823112079476948930824686999578208362803471463324869204329033110661856589434223392409406571436333598286286808406391007876570859080747609979330436320811369083610507789218629973501033017567738980568652174231269547525202879020509826599971158840593040311464467958719529596085287065594687972882887526239003174702090118760498943101100709012932582324268684446700172170083706691467860093371075944880174150317796970070727053682261659311958035745775956375116615743957986205567080182795229704835962443357132907699174170775235281872481761060472912279162384621107487462373582477273495431331970091839914691247692874774335791941564448836217326783474426832634924216902637318081060010817193586497667966372561340168794012941609381833478224848929219432969158185007121318938537028344098237297587974780580391296098333691650101882045785060398162613572470528188877771617485038790617365120650664581997030790631449816159995341172645281058322229947577360804402827451386581201139686531002254944004649015097926563357280053512824826287062459740827133921011977335879319017533051383716393730620045079199017336665331834063036268065612691550551632259982560983211879726103546335387599430198250697858916316356019103185891842350113831482785976366559211558004555167557482129528134041240039932589813259143151217459280764540642399225993145795638061285312402240156906416153961021997440405225039726882463001812061949785521654416145581057747412455891714572169198245713858013057341552338705955697198633196089726863602566899318514967684671297916262696231805289002308432219750933592034897339590325627618827039263987057952066739770309327199342239668049602460161639621305528422030051681549976771318022166224814722661365972515880196320893024058985451991089127978965504306185462126400414978783150589442213518865155812533608683965802767123315942302952897286549975784770137761465873434384971832022531139053662062309846878472538107823214397382504167507043800996884503494419857952833773544129001723235693918477233006455481454692270283071121251395574915898302415468144356454046794523058676689121388242993857708728927904513665492076717796165959682082824056985297364563053172020760271914312419768905605379580356558480866347827922074549649859060832891500394168235920087848911676427498404180239525311454828615219286797839478145208438292616283471804598326789509482057276799714325894264233236982082771435489536881419291313241078159595025442239421355598080322879920921227162138624047766418136726599583076440098189422397358197571767972289632566295062126652937067178822845499803351575406864321377477974552509988925179623284548708689338327589433704864622792684738380092996503833571423366232560986562824434775499397949594789449431984115521947978769162690543102574436434265240261242403985478218127558155532758201155992957434490363750966681036480329762257488713039085037169944006931006056828646473393420580491536465634820382788595500524942137499278254577659171009346582907900198305873357024821430779527025870398833499867445958135036726003568851441617138009958782402783853954163557179131849220739381893241979628189804538332523688516723225171816706818676200879980626814362164589514118656936588722598080869656562221858625310381048834)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9367678401894665258706147816666617844554025347219547197954,696978714916565614411619260651752140182028,2436495720376259463439580762639,29856974733472189105270564448539154,20284846164662158320711406885868053,23909718829193849737751,37192743608169986167325,32321614270791040504351,256314707179050564649095713,2436488466673677744489534001698,37191554706249824997924,34240472037204135481894,32026394321216353145387,470287197922664710911758893,295012731564574974148907569,253902993706008952314097032745454637618,33060384698677232177716,2416724951802412891149093474871,468280382616925646485327670351186534470201,168830049533276940273080356862676570683,168831428945128099163313685052736279100,168831428945123257999726905529907155517,168831347765967241821629998744937042494,159526751795472830711303349322974630463,20690504207055980844744416945902144,18661936430520442461957118448505409,148891629596503202179523250958471402050,168830130712437795253580801739948167748,159525534603277171682691877141477200453,152878826756484472554077392070772658758,160190878817419663876238540909961941578,188758245818256041771140290495912907340,32174472690159777059405,30108185147923100734030,32174472685761461817935,33945143970446965805648,34535655962384952005202,29517817271173190390355,31583672463447323906644,24795162540335207420501,25385530408289024741975,336094070185633119124132440,319167042423459685991584345,423142632894712303955415642,423138205676134613663027803,406213243949297436000260700,308303240906033340366492253,279289906697023172663087710,297423793973223807016079968,3070244848864345375677988147809,3723878398533908730530352501346,493256788495342665231176293,4090253029095270880087980479079,115168219752,4129898548622791936488379912810,113023029867,104430277228,475123491568991181428036206,484794307758040261008233072,109799248497,18986494603095829599367593577026163,18986494603095829599367591429542516,18986494603095829599367587671446133,18986494603095829599367595724509814,18986494603095829599367590355800696,18986494603095829599367597871993465,20446986567810363258725470847242875,155537363788561036078019319985890660988,30255578934535570723453,34682797512225863111294,4863988756925354625,1911607934350554580914412589700,1911607934350266319751935300231,1911607934350554550128087011978,37783417951811477475980,32470161148247404024464,2505885652097600298778958631569,2416677798529620899475105157779,295012731564541987458781844,1252372048728524237751136737835182416859797,499305107572811463172526742,305893801810869576514278040,18661936430520442461957127306875545,3070237586602510439716138193562,308303093296032159240262303,304675134849193602017923744,2060145022143449308805405610657,2416735833167861145145346495138,2416739461273719756116578144935,160191203484556350753141274726090281641,20447046011897116604632826269274795,308312981777792936201654956,37192960029468036305582,167502525477800362327216208234809529009,10437957580782038702062492424877862805999325875,295011698492852656843920053,302267467019820483630142135,302267467019816075650634425,32174472685761461916346,696973397598874853089400212353379520746171,696973397598874853089400212283006481109692,664272391165903886098524722651838063973054,85080896313483610685307660605618066112,2416739461273719753907621892803,27156778182317086839493,20690543825972941255371730148266696,3723878398533314149815147074249,2436525944407211570107343934154,295012731564508993519981259,424343588729932424191021773,2436488466673677744489534296784,34978377824552296485585,165507547520611821815032849010444341971,85080896313483610685307660606423372500,411048357058066173695496918,169497016617535866885980766130150707928,2535592580064181918812093321946,3723878398533656513547049145055,2387020430027524740010880537312,291384330143556117121471202,24015571418791378763220315990954724,24339961177118137820708011818652390,304682365432396758633714407,284123838835811646958572264,2535534550296548722721964987113,279289906678997778231399148,148891629626213763122372377556050383597,37191933081186291553007,163513705180270131314024230653755331312,3921925832277013384419533460211,36306615475246240862965,19230041995216417106578843650364151,27585225980556892053241344731943672,10304672454428764718536550725423865,2535573237251068082550569997050,2535534551181992440460926030587,122302606976214152304122268360259015421,5665048142198713684233763371006647496075973386,3109858921414632362678089487117,154873642315726341957896529512819987215,4107742508908417808,148891629596477814146871367619607139090,10616205632741623367323519045257855438686130964,2228535091960079097015898346262,37045314008291889779480,295012731672674566862410521,32911838036754411623194,2416724951802412882353000190747,309522645467177112707240734,309522645467177110828192543,11017853186503886705130168604835943749166961441,20041001625821284946995588848554788,89892744090035923056325632743114337862658576749356,2357267556533577324573147829037,309522645467170511610942254,89162350083315582296305164693350655336642665911091,86238945400686714621578300019555342773708685972276,37192905966481298559798,688507949324565156694026240193579670304461278278456123,93547434858238931523607815326805365254904916874046,2416720116099134423836301366079,736385646435851453441022134830014390995975022057886534,259947093583189105867264840,2476177510334664067738701992777,309518217906306064357266251,29856974740725743986936139279143756,93547479465173179813201703349397052192804482978644,2228552018249989541686609056598,2693894148418124077380078539609,380830377250577804051321691,694490240901569875063963473154440770360011185324954462,28883300220580402643788181124977503,2535573241236033231802486788960,229723062631075845329589089,309522645232919560387007331,461828407020607583086941028,148891629596499575402064407070947283813,1393966070788699087697145232186981872440168,3423140386208715626,73112408130840983329384587631895941996,309521759915285021760066414,2416735832577565334785567101807,10323273131373531958878941419881065943535282471914682127222,152879475833205870664663127179585786743,167497657115120075139612624473637950331,261155133526676654541411199,222466703393909317098967937,2386999880797222384549306307459,92083212268631027369556719284349004840900930868124,233349840089919731243094941,298631686324746573507531678,168831428945128093703005364044726932383,23204334450932379557535878146888609,23203690676168195185877944975692707,1236242590072362054636626701689802761447978099730355125,308304569071613244523975607,696982703330798934589699265315005591983032,169496935022370334764005268350143763385,475122605873060868218033082,24339485793635942417321298967958459,24339485792427016597706669793252284,309520579431796873013662654,80808416191,309521760167585557207356358,93547479203727314449488581178041817086880532435913,159526751795476457488762193210498749386,36602664199304428950477,2357317124706043034587751715790,295009779797257610433041360,577178715886279451109385750502753301631954,309522645683402684265075667,309522645611285711498974164,32617194543530491057109,168830130712432956451177263646841377750,128285836887637788142659141706041922520,308303093296051953671115737,2535609513438380704522493203418,2535609513438380717724418380763,23041728506159402168703226862932957,10437935796064415783075041297882644528540554207,2228552017806835285576793920481,30108185147925248512994,11419337388781563633315683483506594206147548135,34979170576848733148136,2228552017807249618943145874409,165507790800559327367853769151083320299,2436525943521749829172438275052,168831347765970868599088842632461161453,2228552016921805903403476587503,84046380532783832360624616440868713913669891527665,296215310875440560202355700,295010370201167567222084597,1187033181657120998347065034218413928354807,257528356446190115056555000,37783490022612004639739,658863766021046400477284489219673850254333,3367337155682124784364033807359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1079304290084281263483620213722415880394149778123037654005741393996110320607725606761854371193585555982072994727350240895345191442750575192478306075028134606683021922497444552648796915580153904912063002678239723854212207481445220622095013131583850217612624810618855016759260151128697862252844462518776343915971874223453092791858247107128013580390260739898519701445260514611881423563419738940244188368002807983400207048333355114716390956898799106554108189786414925959006398464747215544334494592881205268019723285443779769123637340535992898830409708512103204803687916627939753688311196175059403974898105294450413230692197236360003853956036739717549080738031686794024664248164887729160080607065483831568532816779242023081905463079871593381203629481237031334048913872440967548596575106596597902701027356937167612411467355489723032612025936592176466878697445994567083231546663698814985549591521623440672574396327515863525876391430600249073908272940103606876096434209689135384988634010931274834102927809435003694032647444196467599386441349424411770104513201504616179235514692018401102287953689609795601801514877523375927395612356432831113605113472774583121659800139081984835152711807535212096881606498911675341913819476718815222995542084768524626036744400008055782902125884652065617992478552966908806866705126613167003168470223003793833302051671779639311274264873458195221873521855893829101099534815905819108648799459584482306695739854240432192646816204669774102005033904236967331543417385001288111674657203060028839321652441184602544301126250170573214794748380725340119634117680936836576777853116556016388052834102654304880529768162843388682041144631791318325078785477917696978324789821279408903210465918561532618502773723867393512516034176368572777489286218431257090342606010824139245266417987378022030205754128487756157093379253405414364956510631140369473862715350402185906439694172998745888128854779261634269002665686098541314015631208529137859794015493889300266466613658738053324902847267221407967259048029333504753519973715567465463247897025672267959233632287328555702143675533414186259486698254227093823501191320921464858323560654498420260979507132953483211828124625056448850122796357078366036768453092258895539340912220359831992806393674603043683088506514301515494063078058263086188733249683961806794469561060707248152899728985073212012652482177520336189469924485551762774345409667076162530589660095950086253826531832784013308036083697491539150178084089639473040998670657989251514723014911699733824401443057438698026169441803877523346892077911115135998010378541659221897752455084148957638532349432649811860001175542485367453604669129713115592866336658038915752589339297263407677348383034312659606718500784244229634714810145466383070734529276880841953930535165355948889433297401790840123850944653016890128723734256642674952211435354784555103574243545690552574671823182030545255427628635796850141987975624717192134179018461808500917548809365479707397338770290632991069421040373173708375372114221138360547267855110844014584600770492519193475058958106975521658633650109775326749889332143164391145781094840288060051126509041314236319278914716508490607362204745947767816347201896001827248333153127335529485431261989608593598136202712674774183564051742812838637654846822242383606194431249126550912701643169035121872395607632104562155010491798611187379755883286705939821308928739937315194057396226011553414938619255652187442372331816374417457305109426699724759118885411131962364710064022947120023197408135584238945353829006938988138324362653448079420254265873800273381835478578000006399176917248918885918488681448535254408974914158545162236451290775289710994763400300011544534367416842712718669871454497188177752984565119708108364933856313090349339753132932954830966662214374922192642971869207502127558452922484349386313678840212025704561735052773018728209815631054830)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34978125583382422361088,1911583752734730963988171494402,89161814849089287120806805233885501874064070677507,2416692306082340262380816700420,19797899940475415060339222150616075,2060175245436675758910058468364,2268149173217337386396398687246,1990830052235756898354532094995,243021246520722781740602389,20771713119577005320567209178240026,2535573237250959996159244407835,2535573237251068084749592990748,1388518894624380376814758769516553789379627,1897365582245438555722358120872697606155929933393633994755939607273302922875245746,421299791304283645894175453230865061169377997839817712275559978368,76513318273,2060165573882382757501375747458,1372146788775303997141987521064930754729349,196735561181581219042491285537764316552,1393964073295534951092064657972656767538572,2535534551182010439466004026794,30994017786384834338598548862965165,28272950397867553809736378883008483992367469150375224560199560407266268671]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 476713817711666605304670468038378672798336070128832424357501830459676739253364191201884123980826146095863792065484038040360833973463618124418034927965084218106048571143113826637339198668146255752626847674968740462914950714684453705826736903011217346879434704942633292293350712959257960772574912682096678785934111445670394075584567431019739423915935902516419500028899824419716735719309184441636872730966065239096138490491876948108295192454054998258722574502560841630708459458699667049456788873091501490769699681242810126658807593104884608569401363771514324480151798170339188399650731489669179465796064768259973642203301849983650872366376918889267719928206845253114550332831209251878691378518067019583167706814656392731615084194248969575870082564186111821634422943458451777550693149817152114351952742380890522800445076280171445740633710777729626809924952001499997791128084400434510212339643353293348473490100052114157262895737534627696580893690623272802460345675667772024486963897549347960424517973124419929237473165358555821927334728925487082998402260941902347107235503046262451583602355503125229392306495321790314955567782491777031557858516057949541829257727723154640245959321421726750774702465971840596101991056075719634383330362039248787473850976248660282035142117109859687200837509842994302397647239450551980321306594710984343212742622963492513989409024980605280558449549318518532214094877546923497457234393426911065898991526500124301965835802133899862665176930502267035108582033300944720902684206638106624749814152635472807721652061046042428681795449214771708130931175070385182562396454217510221662058716330604142827689018150162818661197822908800134583837109020068527786233750003515170171250473126096985615125530842493043751861902854670492312512633043299563477521266793920955944307634077323645417762879645949573352609269936555114112350786338873435346936886279572213921446545729106764068342281185861524792922030834264357131217246010807207334737318040879384570774545952820945546795646823103405285886102914355752420336521236563011180447941032386694958206312788704418456956096117134175003823872515115152483075021495078662302048198110555805472550945399463349118708035629649950766149315072138968152375847497506878093773843742878704437055801768942959981165449059375703630483132191920338695506422669609968881551331849108779820604887634090557954180837956125272955969192860012176625050259317794905425439809440518393282173262985490168534921758781795446531128125198026322924029929242067077056007920800266799316288117879093198211785838723193902743733659007995257734068287793275213552974892567151752204550138816511515977092340207849523887845821009356582658374815097097136094455659132108302470524754071781406907986859128630331632359301897121921492729198755366074096920890412239446839055805874818031807585797855379756243121015736432387292679406557999603401378106)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37634835091749663348284,251485055405562098671294292,51428197180698687242941339505720832662277587626930873080125277,20284826335851861729320266833139550,37634654943364911503199,168831428945123257999726905529101850464,35273525725333334071147,15416473566350498960768513977292653,15659862480384950356288294833657712,5709682301696517132684382637595283649372755830,37192960029470452225912,2297888753102746234897924626297,154873723475100705540079211047133517697,18905483822641029969168373085247363,37783417958408547637124,309522645467177113512548229,128285836887637786814403496406406797190,276876482798848542256011143,295004614078322860752017288,1344952781555650232559835034739218285729673,272040041290279719398938506,2535609513881102575493447620491,272040041236183747312162700,259946208121428378947196815,233347625940143951204358032,308311652477198167364376467,291384329711228145885452182,251485055405562098671163287,2931588307957733810748174931864,11419364606718619441992635358430524696929638297,3525793483957514632296224036762,8921348997653296028379890156904569881210263453,3783298311641415384663353431966,2268167311384726566704895465375,23041778053986333224013949181925281,11419370051901022926415013889685798467466565538,84776640735054916389643978656547945600587302573987,93547479476062880168659717073070500406633386874788,19960169089388443691848181800867749,85080896363065285472934564519535351718,85080409535713575534448336886492698535,70456386216586847059251190246918002600,1393956763190456577578779753760967287248809,92816059602353097675132058567083126540365182408619,2060180084829140869595927844781,28485195987986680092593,673530480411393593726319134981739538069031722925561789,2060143812922481788996877981632,308312981777799533271422913,46405853589673874342593961422704840572632025564628863926671340,1393966069733677060153206421525444180875253,82219369806885551952430649490174469519515274647544,28272802040812126213215385825217195294202992567843349488690139180684810236,155537363798456091254783559806658975743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2520857768803653288166745642227391456077967992114861717954970549207665046738628227768288583741123892470890373160924408612091676820142050153736704066146815255773173362443839336055501761865614101178176047198152851797276326117104666531263673407326766442442210755139529655834694701852016419629577531109223319070724588928345693025891660699501826547504463558786860727821053406176101995327338965773717238661596022494066921072863031111331288881762505361457425500308138769207334539576592703557346596421126114739333875183091156297749550654629457373233369381161276358647338636299071286703849811743353903643156726656243455457925291245825077784933461694547587521074869983467544003317017412278389276628186917742800286778959554804386983856707774697609570629005967941877159990040332402597351864579151581349610869216190770825392494564554155852427607746575606378486819158138906818787137952239227198959736748196008741775758634234990064024572866916302483565255383749269317822255419521345798170556700142526016115333667631606028960089477203260830644341996299471812276457237967165139352853776358430902000570530536152116361952194875680798483563565362114314623945370943649213040376042177768691418572371430362186982899184960765332139489457641295295203873415441055659628256459075133279538761235344082433249686574769835335272748297069381675183652673710374727605737235991085040402401929736676998548423307569936943404060863949834588536050095823320007981797473912165408347887001259752123438810653036392081351710050727055753130692924345615699395231181907180244801189806528120477038265037078409224360409691962011785581224548341264378036705992230029639065642605405492396747530694870970561513773232774974120521647419289035688639978813681968066983075699663129992038280692668414148227397180096736823535000354324159480537748332923662102835837361474529566149300115873102939580483293110124358255599108563813831484711624303594620195547256553836975328369166305601870547051097983105804905249719496575306471971921481839853777003580288726716526523675108328598566542350712686974572937766578429313130358013866714666746687510646037185232446685926213474334908002177195742173621195701790998832223966682264159944581873010926868821317237577283863668575739580976813007793489905593212134046128127276873959246099105854591348661002556168548084316158661700053051405522797692003391172665153173701944836270918325392273902731363734395701681746362338717231124115276761078412722446488329576718244262021006618425933574935374755996639911360349672901343266587829660804574558564809186623863644037223689530528958956064957226609776785048169968165523058378029073767301050226768308516316183865955554672086298953345082298433052466525335834699563893202506187616582022854669803085998568501747439059562729665468470013454604456321229111735863958895545129586291291630732135016710535570829072985734544657337161230477610436733490943836990604372672561284714388351357159508873652415220004921522129900995514213750707477746131328095282716495525181573481947223734)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1881890118967272017599482239073,3783433712218764044866278070437,2228535090779487476296339364006,280504588657422124186736807,297424236695074984881854636,309521760131528175302449326,1822466577016127052733388953778,308304569071606643158718646,276871169560024181851691195,24339485790008722218605243905120444,291385954105731089848113344,85080896363070128997650544478802843841,275663572050104634171332802,304684285785520993186748611,380830377106427428381628620,276871169560024183193868496,2991152077334816495582800189653,31073909396492041102154636983474390,28558900518836120726630940724336856,577748047203870848764189410925946095249686111170271451,34683914569881133914332,3783299521305122741461758974174,1257893375287558382342231791844,233349692191672781339007207,2436499347153718307328715692266,297423793991242610278897899,128624633983424574551147841604515216811064440690930,93547434880024315058628619220412067363779952646387,22717170368644487329777069427562740,70525884668441265393726663997870357595460930246905,2156157362647953696346113813909651227842811,70525884668441265718284831738144512357772428450044,295009779797226828402891007,577748047203887194282557349970415207557450458768546049,3723877189607782855722345994498,24015492194255641885658020816918787,5709682301696517112872505862614483629014391052,233349840089919732853709069,297429254335577019732662542,664292329748109851069134687919590429301007,2386991416988733892787251747089,411052931922660649335396626,2416724952245188803124070226195,1822468994720084232015351912725,2535592586410618531096072558870,20771693319791555742423152992590105,148891629626217389899831221443574503707,309522645611279106643564828,304684728327017047778957597,304685909207077049893525790,78929697532651571634249709438057228552186621729057,70525884684812708008226919194079173929654294550819,31436566948994058131752,167502687241840722303115969454858443060,10527198670543530514911232803624737251230882104,304682955638128525574445369,263867417055503993134051295055470270780,11419337380806601623715747925325824802231818557,70525929313525693287244203809158632969460351113538,11419370053230332051838344369271301317020490051,2297859734160186512993977276740,1050917575945976227152686188189920475879760,297422908529473087269968213,31436548934595548846423,30992789678531565876379096182626654,2228535091960331296396007840099,128285836887641415953135669115000592740,270831410996936424983107941,309521760167611957566511462,257528356446190115055901036,297423793973223808626891120,1339504275108472125648408396882977426872690,20446778552776890976761374972975476,50624581018028007881570923583434969395296231264902434843924859,37783526016212301486462,6277799224630369564101388782113615122493394407999947020671,20771653644048292633368841747831168,93181702658770405382848624351819680917133873486210,2535573237251068084749593450883,295009337021345646195939719,1208811253221269949559564922781053369588106,295009337021354456516270476,309522645521220304209156493,31436512846421143689614,31731696813386354170256,309522645737428272843037073,28485069849815329577362,34831578539479455078803,287751354254497071139166612,309521760167592156693436821,461828407164722774384023958,309513495017302269079624087,1393966071681323180664104391684639688628632,309513494891216874286913945,10348711027228383338439273334429991697135835546,10884016038237891388555901936878775156598512027,10259502601916390120761231967085501019817122204,1881891329073755308344841181597,10385792179652536075982462998845854,28640030157251760480053460383963551,253908023169185266345754480522927446432,688496257177662038279496871885048805025810115932854689,128285836887654715170421326130800630179,1225150123988847053132003401305753481255333,1268714906936699775989751962683338706000295,2387028899740394648785576532392,721420966063452619220789483796481228892618964261018028,1393966070707579383026588727795872801102258,5909880553626205434426149073358722086619594703364264171956,2476177510334555939558418127285,29856974740725743986942751649831350,696982703330828668123036808334367241247160,30586745294861335454268602926537145,295011108070930515604150714,3109852884902137712962876283323,20771653644048144951325457062435260,2535592580064181916615486478781,20771574415884892673061346402081214,19229883518339649644454964887427519,577748047337985704003394922037896592885797567940401600,147561995675193791893482961208871524803,577178715886418113692707796806582042565060,2535573241235889101223127456205,304684285605361614123309518,307104351340303661748001231,295005056854223827994548689,127330170322955706388815096260486931289265286330987324803392371537912982242376822577076735]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 61771907541279312214543564150382103723663705631728505353641169679814190633116102006095076496131609228139012688235152176519507018370330630753361857538455866451477907854265727824888935385323872165017450529127832785464393119192959785145321475266486848801447686792612819959197862131411820090849832873192585524996419336434406521036943730056493993729313175838563063124377232894454637165882423024614867186132190010456926084240645909286523502048119509795361163532104090242520908594594380334803966168629645835189816079135345802456258398762695235420164537081870077270017650980850749083376094756921698523039075309411340068652406873783036264728357745905130774369607217549573950446901996402310205549086622722527769034974366177804135282019846702440232654750953279131077699667871813040145860023707531643092932931737353612230429115757210566908415081040373428817244658786925641661540330672351679458383599740992537166563896321485409992274348787134232382853433650932283158151446987847775522779144878210152501887679261784655936989098131838899604022324601764929773110779720554956958874335724037805405620609990161006738682470954318302713745294517705096632603187665946525609618310653696786290670235243411118679418355866234876142446011482989545921652243826191726829956891056328507288884637644232899669621815283491750380607305958550199695421413669741627618513599796602633950116677268733388306889843290299945525351029113257910602241773766678948809900666550817619244237779152661325138531704792272811816840736417562585866889821905029473161834422439663915137897093493574342730766245873059096337574558903608465128696091842644473024355238781132833301041343797671613639453572385908065352155375730867979696836202674147458210184111141109915812686180306780667993598825021447976511500243653030439617817222256081692161463098136466867708519427569756138861575889873592410102899891853171527849126609671804401252925420523132299865342987616693933015459792430976849747301818216129263105072473396996373896019732534432917667359487772584261993409618980625430135871445529038103005063524169733179769805964065108984752705554092332530871478809142041194629282163559781334695436908614132355770463845292859199332141762085143236886503355294695443171491341815103809752061920688781682487863792628586513929164176987007064037786925480772005870428404689248134761363412606949921714911429250554225267714972570260634009048055891549600420523542572621336346136222541839147098648319696417586160778474222764159905161761947447470597302267241501832563618112116781783433696431080285624471352219169440215414851231146333413838534630761894597966383829853334805159532724742593955762940300558722584901641136602410098121375120257853256503042146586588585543187220111176202492105122863686151524652878288496856836379476860423702666692148256022838131736012010816246893976913018842910544913505695003324366405265017100270797245486643169221479208778175117148305770907513057990610354018319959125301404720886557723021637901160831795397576185555853090587793782859770806790192025728883135458740230918943535733381593150356755792281189096146673333267884756286692428748188743652201667565540315275043444573219647813721528461388329078002042052758025295517754225525867839299643904977389298186246457736201746902424608408890390313149602679009540380458555713071744243396746998701174485260184344381013910783447396234875916906377385570069524263542515811609518531301344485831341669932627732344248859255503248899287287390051837341833576534566068251582079442465059089542047203348349)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [276875449258699078823483913,11419370053892349831970847915219576477934066229,88065688441405403874296515601412523857485944986184,259947093583189105867463241,222469359995307095705197133,70455412472758985807693058785398692430,309521760131525973862292048,6277856097138281822148404098427993118205193944973949966929,298640689669089370341251673,15416473547005324375427447540619894,577748047203870838129391799830986838088397527143553657,24340010752750362510993420037790331,257528356446190116398078588,2535592586410618522291388586621,2535592580064181918811824888446,93547211785431461767656156290055626319354425907848,2416730996874286876269943757449,93547479481507398039365020717287425606234222828176,70525884695703738159716951844246974868993422563996,51026168265848279198103107111838555153307889718161938090695329,2535592584786602444881293974178,2297839181092961383599183141542,2535534550296548722723575601833,2080014525801965701908995551081076813109931,299842088442397217666112172,23041778061239888141703923252992686,1225144806752295842208513644083360374332084,1257893376615039324939317615357,304674101705382902470843135,6277679483434107968858793824477173278394860846128934853399,304676020473101509591964451,37634672962157171809061,2387028896198043255503705381676,162183016791570212783332261956053375789,61149518437970387446862592061469236016,19797741476890780271250157168892729,11419032459223868433424186042804845295902825369,20447154954256502023191889649474459,2297888753102746234881818401693,2535607093520453959427827047326,25475964284228668315058909844970399,19797929608717460338546900405558179,2139403409131369572242070608804,287752387272158597237545893,307104351142116666948590502,304672330313410112979901351,304676758108587094577683368,24339961226686310160317237124537257,24340010744287881575528233358891947,301049243176385011509762989,297423793973223811311672239,297423793991242609478179760,93547479481506733425396842448399681468852675713971,766337663667716214953947452009817035963167744264707003,3723878398533818643129607953343,31731822944967077960641,379619974628471217819818946,3451292827280245317214374405919075488287879554375418933013253080357828,93547479546820344515704380411215194077348700265457,93547479416151915618064010441279344823549707066360,6179764384688898089197195415286111713722210531170459851775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 324648847848889191143007045421693959225426685118143899710975647239064263015912489639886196133413687117127808456441785569775794252248527557621698608841051308719399215213255293345782857681586465094901891261914319921406487192976669452499906226059048827899432413283551390234669151739882788569488167835997427530349707755628833078178679326993228865314763076205441735002837657277091768094135902098663564556708148316851647784067111948719784963950499411468836307529260838451201054185701335888741600623328416864661917609998049098978873751279068087627187972847522771452078138631686544357553212502925749757251583825209417504604071633223564895004592853149137941340835142044749837828591154191602928049298892806481659098345057343415786890266458348479313983445622524676705188486288407072468576135564504134659782985837336983479019859751090873940568248281603977568294210025401327301076964793822607602777785397170579922327834695484369364435778312680955701548289770803133873513176889947333957330488935621198511847816960486579234821301042145490343066207522099754375978189341812053867368308129635075751672619821550285149012304302839277325432800805979584596856911263797905359319012234531825862324356129653139795112423540287884174401296727580080674401617049939557934483641150341770799985708964037495031037599977271080567072730104561679502832413459683936919978950167422873471782059342820787716432104464971638014055702944330565062268956986546280759810174408228276504044832849374638156277180409838907937112201851704350630265833146014617485245842238705257707857443491858274767692672584335004121704144360548699988208939024323926433441792175089985364820527548919772519067896296180179938062870900195270053867462672009530585531619010517006877518806271247293304834865891013711065000263659556037139213331364197249191450091217323918537771993252650879368378800643881792258664701035595474931686866617157414812981298010968619516437326926409837258637757129637287836090575168345914485122083178274637406586783278043305731214138636504533504047027247445047683753344383792232518780576120151694051376871587779307022744172076552377477473910811161605811737596599878412682027243002446718552559888830238853613857510044166898095511159012771963488020168165738655235445420692341173943995215658601686481240862698310318321351212950098203251553737470075044357238819353471883993636687406634746110707425059916401640447343084320842597637977269042694303162710209497967371248947579549536512888127177436060089657519360335383348843634044064781331509983294330544367896182293434077517161080546591074814573747030024699952744919960537551596235232030405985213879803355232938399105650311500492417535350814165501726914374942156348476601880436151551946454103023461105868857017292672514376062740494908136398834588514259781547031167267025586858646220510153080741689460898475303491461515069673274991615396080017225035263200726272519288068433490714682547112350411271574639367601996419255063795288263870747841059898694247003419137933896502236076725954003201037763190661981204641613508090834789979675377826555030730025915244133853658243758284265564315247731272522293816340925728)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11419370021990553414577999317725775884763700495,167501714032847692705944928265952959761,19797969280834093634738913020615954,7356864657108652269365480748969000631875487073963955330325,23285474029140240721545706242743578,308304569089632041884654875,279289906697023172663287069,279290349526967332749221151,2287946543324916370087401495845,11419370053895433134575256129735909220986789163,4103816290599479792122311665905450514641460529,2535534551181956411663907069234,309521760167556972321348916,1393966070950968268046672878620760686337333,37783417923224175549751,259947536305046874896702776,93547434874572483107413434001633955127505245314371,2268149173217463502580470619467,766335834515710400223436860699975486343773588639587668,276872497725597485986127191,257527913670269359289572696,27585225986601521151314490605477209,696982703006072392492839293779185393868129,309521760077513567076326755,19960000754931576289883107172818279,304684728399063645894778217,379621450331966111025306989,132938459470692205918524799436208348530,299842088442397217666112883,766335469140301067497707309787231116175894378179894654,421287938689369804277996297865334491808611135688429585311051718020,307104351141907758397037958,33502710378242754944391,3109858921119466405711731137932,257528208872237526721666445,3109858920971676286937010707855,80808811921,24096701077766579878466458955324819,30107896884559181421977,290168320431994189867556250,275659882268902548737269147,34535655960183508999580,23024130987472599817629,167502525477800362327216208232658148767,37192905966481294400929,6277856101159507720085612732631937580844143844185821584803,32210378058533202286871495978392997,34978377824552023924134,34977837320018503048615,2495990595001978371716375027113,19797741476888418943878138688871850,304684285785520993182588332,1328614573373760725557338369930098065710509,163510703383652418382148109888631774638,36602159508052907957680,10259502601916390120763653950849445984634543537,15659694097567212688447393966235063,3109777922941762106782305295800,307095643360084993251351993,6277862084911159010993680979094489514886479707306594835900,1050917575783152362610796939413358888754621,263202803057611535198500221424516898238,8609116780815584194126561503588167601837481407,8609116780815584194126567407302886924361571776,8609116780815584194089084803180114099837509057,8609116780815584035653313579818413031703059906,304680743055750565086502340,2495977296375096620244014636485,696982702843813119293798148591810379390406,297424236713100378507419079,3109777922941762106782305394120,149553809418003654329660236111284149705,3733773453414660228882807430606,309513494891214673652784591,256320758936270567375510992,170160738040838450701179124436231822802,16227839290855982167768877911383507,298640247019289199914556884,2535609512109944928430023744981,28272154982345256440998671745948206370469261040768761830104342182721265113,37783526058001260551643,276877220668611490638077404,88066045449350499463876583234108747195416139668958,19554540751510344677136645176434143,37783417921032668585445,295012731564574978445975014,75110144357079076757814538012160073192,37340443892466804989418,20771653705709264943968912407666156,2535607094258269659375781158382,5040556491922684325423984145753546039837105648,37488323995253813911026,19797889998264751588655474400468467,309520579431856258723257845,309521760167592153471819255,18661936430520442461957121938169336,18661936430520442461957118180072953,18661936430520442461957126233136634,18661936430520442461957123011911163,20446946948892812552287798670794236,33797732176031713467901,31879811257309774585342,34093060229597429734911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 225744472491452329097370828325244263333074756057148224452581310326385200228470037784534211715580607962816994124042920880858592518958862182056661377778347115732477976756186086590883691490445139093592198962707714582853030649364240712049367567479640170799871662875604567624645564386320602897047460273127706655433875333691515570802008125555803160272146798289250882611016431993024963218161463386573914636140875926822609173287979847041398066076650390625899680047264047610881210721520830923210889999095609644843595035931764188505545439719925541412335403892274208121704654210723124756756114633016166366797794056211520438903875275830422518838396009984886670514393299770430011433573900673310384588310759000975916744244254597342715854207724445818426908446082936322731112715343191793074737817131406273417795597986401750080978932840797458412571232096436883896480495102110370811956939384215395149868324101359614385187689364530348128990836267096010950182323403690048152628427433735948185491700846271351726223657704267311529235841947857379409072711978976878369941360214501063794112211057826854654800174446924639616530651091236156703900651201063839254803916452764774483861332636741945623432286860489839042660521961253352733890185465080695849332873174789772161563459667870117541826453751773595439737572423174652717824914101930566884740097221634852689935860680630040180132989267866092880150056898711236031490469185461315371292316482952909223110974290542544659455483585797018092363916865697148472184925565085872005577093934332086361124612343841179829759026860366471084058168234487217061023953069200387761229324183548271513099981297919303959676511597583085966311265847814094960620144100764954310312070259277430512156440351845904918540295481084613547755045776302275431206883126051582037232308983605081441967126407260066824161487795141512249785879890757125862697659825592730264399622461385429803541667288245517016360728411535741415581742031481062525400634752482098279174824278585314568760630475383479498129724436329500829846392458474618910117310312392334787245625377635494210868005795524942759837867502845721774865886552157260298476376724119518458788787015086713282046513510893683024956322600505727756807637246532787334204596741585529565174386936473023816788505284732035223044562881251838422193013594564671910746139118893420518201116551260128899905410191913891308916493607628792793468582286756868986209171753131272025249885871668938676315401580992610355504997719381162206870366945542133555090400132906417003430169068169855561877725638231419461495207108417296552772530381301705559918124300546289355515930266936634030919688513499720412228261091807875092658813017589521470860897721592668075327594637455840896476992879360106908046288312888998193091118799521286843020983474797937584561619850757143475800251205996503784125626317441826167945595411535072994965200740617148081266633523993360852199680649140421424091433715787691226454639378317124551407231237142305948832387361177729330764268646200452092589933700167489060129197542541478934303999480222782683010889912348313610718605800905813577771868967631353992919441754225428295320282479399455492033246745810091829510802707713617807675709411509254240890086752406792319163919033181688285129717079128137140989)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [31436548934596890369536,454573966659204268369419778,379611415068972046080712196,766318296317640132252556913928125846739836346876468741,8609116784143441575122113547385321271879704070,11419337376151301485308380169782299351291141639,2535602256783509215467315273225,11419364608712461316822928807667587830578552330,10750206108569995580218147178005457656229010956,19797969280835569374275809464393230,291380788206617160766234127,2387028900330852615120488766992,500936855043853420011245967674161800814097,34387865826016434920982,20771713132870466951899039718579735,2129490217410944005755097620001,1911607934350338381741066952232,10259431823184151744720478968499998106383687211,309521760167585556402052652,85080896194686101006411829217623580207,84415795418963151149918903067333926448,64474454428924465145944010310200106549,85080896363045946349223546603904474678,2535602256193159342121871711799,309521760131561158234906168,84415795537760665108909697530328292925,421300192867131269571819078393951708396479536834845336494767775308,160187633384282981312998800976426966614,93544713905961930206610951407389498603440818265687,307104351286267039396535908,307104350853677382245326438,33059375942923203681899,34535655960184314306162,19311171596153290128352622249680503,1285058431625092595265081360286119108681340,51428246199598061159849226346356136989520351883549409856102065,30107896884560523599538,421300193038797708182449954500883114239471089831749670060349103812,280504588423245939216588486,2278068411928764948969374490313,36454819997761696734927,298638475717465376837377748,164177508109581173290801743610517528283,2268139502548740295503004966625,2297839181978405099142073556706,2466275192452190033516806676196,1911607934350464524315833278181,2446411331277012322631297146599,11017880409094863091829872018712836852854693617,298638475717465376836853491,143573906099076557674212261897181208312,2317687329479471386641550941945,16876985341730815025291822091378433,169496123617042628651352696412866223883,233350577923603294598209292,10973017555918113367307114846506260770368397069,10304583293725074771731227631066899,404840928272278637510913695767989503609910318891403195359036317466,10750010103267706330449786892799854421198380827,8609116782814051270535512596807381125846408990,1312257092684046182916233751538292435590944,721420966018823905569598275556484629714281802390970146,89162349887288345716755216119662586878861321838372,10304662541230402149902887970316070,71783180135056067456534819369097535272,167502200899823163720375942702526013226,91354825563099469352881477107668464204000975003443,20203558037274736876300997704425268,19554471391804572695708851207872314,18175247745013814934923104518807361,3367343201196612523255367606084,19554550636892048813017400013102917,19554590269110882660295565761191751,5397422868256576222942592220829287417857482570,2535573237251068084749324558157,3451190793743317436645345672112818160863291918177449384452698499751761,297423793991242603572076373,20203558046949685280155377076150102,9545807976831171804191335983775250537387007831,35273525723131891064664,152212265409574695001449565852514557786,290170681885480184268201819,1285060426521821110182087926701662826012510,18662045389798590059996997910142815,10973017555918113367307114846632332972632448864,1911607934645828633059867369314,18905473915493938227282291199975268,141578441443291740797876293526204850021,20771653668227251747514793003458406,128285836907467800428211569071195299687,10973017555918113367307114846632348365795237737,57051033483196848891683720550223294651955663178132226476220275,18905473890105905575423131390582652,83679577853977006280740295079607504006344085479295,1344938158749622383851526185704741595389826,265995560126506518563168131,167497819305048084817698669675062665098,93547345677040861750056965676847298163522720407442,25680894486225792442261,304685908990877878158270358,233350577923603294598209436,304674987437328797353287601,11419337386785125451591334225745577093277065162,2060180081139954184440602861516,51427927407593909501159118255712809966331557914129363745251285,2109683177520211613719652605912,2109704938332592719011907379161,1043089252608867325345871925730613034595737073431992394592350410704266997264237245903353618431]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 585646786758066420568848171889062568164444067900361503394541246384729034006632191246234440607895014516141749452310964826836501939422283927245976270147354352046604065017966541937668666321854167746910506194425835922143809458331623208330225073828932792106010053347146550727840045821419897138331741037521328975770587111228086313498428806754354122709126685047234880115279442598128185529791629222695737995937804308249634998990917893798161482710994000793957113594757120206327326542978849712420924509768182691769030794555608585023328955914177957517446160315262032886956140691720953658550773179775255498292540483758460085138593501266248988429425537046397951153974510759459242235475590813722409910491141680261070470167707696453271664308561207000636651845673912226401836199319720596227383076607878875074632512805495869808561641440349600607952769205873738944927081876853193492497664667020292264223414781458788590464670765015209181621914161933964464164787942084574809313279260052354573048942813167187600644197444445683405466450575900133800187516132771527781681535271866113348379926518508575011258138578532167660718245165421443713253073084992376603406589858243413778412965396134787810511436329506654026882362140925716292404218472663322772702135746428366921826572485954478124855738850650557341425745518894425632407976762114845215073032777312855861695708828335897477125325953916519427967167228593764556497278960441459104582209717821039276595572482683712353266480280554026473397818057047669394325588747689803831562741775315632420224882898716943224599526274838933965450309572197495201585073944983317804487887174386753410286634568623412469364323281432226871944912628976372365216305697701932272740576025321079544796040729565321512998523734271298487192961723934771461295151647169840744855925012493729843262633386696485656266909090387445011811325419826909653455004924817749739057910260106620240492575457068981299332780035051338378266747438885598250763154326495547805058367307874831799457506651286232279686179781649127262511425127438550036147814809984104727343517335028512662242820325682450700146696370451777050435171204380366414252628239529247025101390513292853042371623069651295441840818473765608913630748910090528488930591388775771332530435090051495026294535848284001524195819915598007225155040077972426802882025245334828577628362220193325955264001960101548495900476024869510409688213902872438402133689662727306141494725648322688683263688775150973532474932636003927141045333048228480620162772129039040015130610207692491640585031700996206163271772433866298394741008250022414240030225118188990510979375508086660870621227883792065954819760636821446432831756645642001891602045848791569486607937378566324272884458810370871504153554148556165986294544681445214882450671044778521871811098643715986291182328269465065752947554960559465311457969276400747698603244917914748283423624437638583951019323120477469312502631745287089141293628305771850074278177685536440581063461791520222310802880612221161065004126112611748063489898822844264354426340797058708553376604474415569484328256384241246389564610227937945702911958219718804791637874619205010850256821243922287414667699241405471615731675891733918866706155952839582319831717075736561618355496358777403038358274801142117291848251010511134024384989599839989678243974309872420704016966381768002140139622674171411507510276851692694435382)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [142907669439079074965015082422492864558,28558900489821015503961362915041329,1393962079453531372617859720905197270999112,34241282729120212590669,10884010595049248480960720464255029046180454479,156867484299509867449966066877606010963,11419337354883329004485506833421118491369840727,70525884684814037641940226870404987506343213408347,169492229354777392423217328815712641119,421299791304283638951864253612605114515901923169850351794800468064,8609116782814051270535510973349774253969252454,214005550966275606895304815,168831347726308429718732147715334512752,1295952120962572566706232104189838925242481,1246922878235235901450547002176081206190194,1393954772188554867245526414733185102913651,1911607934350608661488235716725,20690424970430395403165675573223542,20690425021205870266918841831923831,20528145930082473419755090387411065,1911607934350608648294096183418,19392311141715431363864254718943355,18905196591537105650241553986756732,18905473899777902572292099848806525,16958085269586545289489841305165950,18256238712382766460960058931421311,299847992139194518105268352,1911607934350608595517538050177,15659892198200186046871418579722370,170161873845825580869994342585843851395,89162260896671001458924075449738733644253213794437,1377615236238686162602648424562625886036102,149553809418001231164872274279507959943,1393954769673149834263578283289764945207432,6277856101158258774905996774360520629705232885428893687945,304682365432396758633717898,1393924860826260476102525546278493615562891,2495990593821332564853233459342,1393924860826260477311451185716152346615952,1094476377854655469818955178066440256757907,11419266602071928992083837008440576359844552852,11419370047248724941167808186912441783127908501,11419364598740655160385457239768908281861939351,766318296317640132252556844593812240201623919130058904,1393946128717581951209237979977646324850841,6277862072853101458874387184628621371740876177729989812378,766334009378339660075782432582270501764376632499904667,11419359156883430956798402763930348982917144733,2495973667679122206547114369182,421300192646430947907466758793183713805074236170851040658481127584,128285836907467801313691341991427186849,421300193038746820156092279694564448115433808448830831641555804322,1393924860745081320086347557458099702341795,11017815064245616670471585684354815169826136228,307104351286022946472632485,577748047337996596362936667129874585538470046795833510,1050917575945976229570685185181386416857255,158861732139440048581394242415785189544,8965950487385337608765344037705710079495905449,8609116782149437272643054660355484187138465962,167501714102182008230728296583543562411,19229992473988068232523951839387820,18905325337301191329790143495676077,51427657613545448590027195040749648487469960964645520357728432,249915310332793356762895686434809454772,1393946128717591860774624191006365151928501,18905473915493938227282279119986898,9144356448973339155456318369482044507413815581,1328616569487384284585354351132468401578358,156867484329234935945444501988050870648,91354825546755946530708043992379704494323998269817,11419370021990553414577999317437545508611989901,10973295228323362836864734832803977547740619155,1328603938900787056729032434325814433948054,10036386256914726389912179803826149979305025943,1339479682118910323157606792795197630456218,8921348997653296038285828765710877072342000030,275663572050104634171335071,24340010744287881575528233089507750,686214172418068989728399195104092312877794535364458502163018981807,29856974740725743968921741038100912,3109858921414632362676747084218,1393962079453531372617859720876601376154094,1911607934350338397138793144815,11419206704401199876780991317024032465882718704,10973055669537131685249621953224690689866867185,70525884695703073383400354179295054100522872513015,766339855072482532977584347588648564829780768548364796,2885043433068622369203773311049649412020612637488627037965565952532991]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 330830047571571251902295120750444363888884533044620907611582628464874670488535350316287258818903527547754926511577668329753106243130553119340594964966223552090827823982108519532553777805085634342816529202077596773266692968892811515656655600526062901212697891152304160599555989347554608325148370167860290384160623083392843221832415769506620387973296768180145578625616256977888305227000258214659743365801083427459940693139412813169708505033089673008174306861180724420012583548549227704087735658472046823310500308994498451102464060973027723454589157195272085763602996335815138462675228894468622520539178015649398031739262197286226423688442586177489265466228202008400506226697305128107161631482190018655924048695070108871063459255920237493251317395717762394028652396532801350672302175712079646534790819211800217982051653951743174144414694534661147087190472265741892459600161064084633226129409078187203604285500168542091984632734148642208823642088345270479654482814510147004962298852436552247538939894694827145536405644035075634060305380454175727095564232188118003469643376397520118537186474863987641924668497710454497471200120081968828428854077022211866018781380434317812874481881604762865641947532677373703973866735843040594816842874027473042329690711280085634587721701073677529745608103845411321739809637507385382716145972351121889636254905863595083992309415790273544323472452385676496352651349936588781953482201237671938407626795780712878767037290940771901580408792976367542077472496749460889090318240970744856377553521265841758420138288125588177294847059363751528001996103615666691756169713160681457526781373801797968898065971181140607678085020243986735884343954421258046407799287665376964584972475670582652163610142426798993232691931051922102516295011856744012602430718317232251456799335937409055154225990179524236353235363367690968171504555840244708534321748353947594123663734446039753716893845542169654459934054631258371910956689063992831765002925364380082348196648994684289253320074880910122009579086459944446546864085164566464865131699002321477275938093893458368748594260682239086347274267114211486674342206402522437854696424261314616965211219575874531586737006229016109555853274722316494083301578804926088265337494420462145865999610592629185259928460610027105953971875452819137094137629931054539658231518141684855152471867682851670183366104554462726885001244107675831159131975029897328014853633582491046653714515290323780325310387384534069220886484207732597624840620952140794554909087792971575042025238740310092052433009737077463930452110251450960112747029246249236353262520458046450216830477342020164057012053720933905309442811683996005551052683872885615303205425654912702952461208898748156053054125023707967049034921433969659909940620588154333161157832561699006042288474363900278716269153365649682674028000329299128747120520537579266421762454403082533014754880890700264179157571113831622598754447214963953422479194258478118819768561778091901025075123460836606732324076301920532460858708680941137692655019838961291488911102350319981228079935892298885294018508228128744749574036846158370686156677072019374051605798769039138897939621575789639568702370673395074316795711569899534149386991119548194548471528067216071963941272160456593812741609435892710267121)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [577748047427205023004401269508071070696956733974553095,6277856092753776915602206975396150893129390109461908464137,9168718792378057743943612610028043,307095643360084993251353100,15659892198197972113332198503752208,4071373243315826055384420419149232537854747383921403067552534810141204,28272950307354558289489816024286931168893161700686680557262246735424496208,47610640308027340479727580745231979256196278139451793368064728,84044953268757573032165145492747299949742210818800,93547345415675422388484121195614476442278154380037,25680462072491843953415,8609116780819803559325705894949299142482371336,36602375751213969351434,1089031860065099614048563081745207436124940,11419353688436941209531753075402275218391474958,11419032459223868433424185599506517993241092881,3451190793743317436645345672112818162810522112597140565611360411362189,11419032459223868433424186042804845292681438168,421299790813744386477050667547797486812725011142633190239702393841,15543218856993626414095976808537719582387113930292155636211816255256595852140995847167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 831740481338919787129925242158417880867645947936845762259954831905375811559952811036347757503978042493975385293446813520576290955048670079273361923006345648109899374188084210618556016652529100687746913942065897571035560369576177652738569292195560633069543769218925548952050675452797605614845674515685756475317763102376980643101667503241993958145352874898933032754882238037848781735193721203216364454937155152509840097964321339549933607088851861001591758564294799908444342586174808895140266670831526734972967389020367451510099462472764417214853087753809010081016777835835438028190285461381084506077907329689518827886825076167738487717749393794450839279165114556868965593067437540103484136328131997125206834559234263461668830773164924590299751341768081516596914625226950407778200127776507742633702789402441094886950044996335813353820349411850165300077001053549462321328612936356966738623256526632251903283773131122239750439138313216262748399419210509080770119033294260942740628880275242525392584056185000290613035709796415134981583630929095913525728952284018345715531714213736160746948520817877535789363191064780432156606087318800276720637207664971328799679871196121417364679458859892873258294391392456259653317453197736656969045640243045041968229981308068769895386983542545474342475114169074825322959688311953184262452126484793828079841323572596918994035803790005719336195536349315641899206960140324520822306034695570341956439963589583836910737518438410006495305136372900256578069417953486634321324437071488254034580962219539460852509263611436399100648000054148910066062646970908598342082882644513660580255449850109888102865556173766381119539119613815801673570524632214500631664508008437876553828792472396334737588577613898153615315398280078096112752426116924246434128384069292239362275125823190219395340088016980485565736719542493692525973735853232287538048772400812900637631640495053379297626370170165355807783593802734694961478868376575698643998060978919302772330681083306735964438915038722764831962533685576419647046149470063122850036843317571487376266717355726441840213250115290028869620969707420058227129009443611008950085683192857492809990294526303709576542703160315978067470099324936054747921080306128347296780458563223985511214320669410279847779118152664923562466239979995998216460626664650205774246544824592540443346070098650830317244365904229496638950548582442146785302822199830673233977735704109163011097315578233474727361776113036373209510306632183191676813259295558501913871148128810966106860251242916144226629959212791044292366132434332577320722423261224557167680727307349297963042340665563138047440669074916580242956702105695751671669982049385335523590767492978413099828298718164944329716529636468395634371786542481639548165641127043719356647409046889090141730548969837300343442139104624037350240927390916576489186543712888950456552730007686578113085968)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [141578441443295368017966912191336424632,6964426077548244185440535353291823686348023314577741194433,11419168574829336219007628999615900507279107267,11419032459223868433424188256414175940476052676,11419032459223868433424185599866856544186836166,51427633126548811665055032024246568165194693790814855818028231,766329624471970698979738720647767647383730781253182664,766329624471954351468908011592058297279570145105585353,766327065505886414805927638576470898074522199440925899,766332180761622519478097488918684731363337199871763660,766339853645213060206461920840518420617827873164010701,6277739354579744291066164240386958550441270405874438284494,6277679483434107968858793824477174486877904496018656240848,93546096737294462871559187803241015542416795935953,421299389471650955413932929538012307149218343511227861683603416275,1393924860745101127126975781189740361884884,2228535091959916952034807555285,284123838925883639505986774,18986563948292720065238670629545176,164176940004027356172649950888249402585,93547345415675422388484121196352346205226536445146,1393953440120635495689278526607555170936027,1246944147830448156410478256177486381982941,1089031860065099614048563081696828924503263,2971192717808579287289848702177,2971192717808579287289579316450,1050917575783598086316822705614420486563043,70525884679368190299820511295593066690797121316069,76737569292850219765092102853987544260843851358111620364936423,2486067724937830999036373378280,2446402868205871119064501200105,2486048382124717164969578079466,1911610353382947611049730122990,19391895189025347497818511306663153,170160494513226768618408004564518053107,1393962748367726925683835542190218312295668,1393962748367885382008864070865405400196342,158861407224740740699349487914275349752,158861732109729487638545115819011876089,259947536287028077535208698,10527198678518898568853727439398164824097432828,152212265409573486075467856828914607357,93544713905961930206610928431156368463368224679168,93544713905961930206610928431156296374983028745473,93544713905961930206610928431600189208245646566658,93544713905961930206610928431600189283022100931843,93544713905961930206610928431156980922127462868228,57454312761742336458588557745893563283739842188760020039705861,93544713905961930206610928431156044147015616603398,57052578250677588889703067222808272630690997079227295257208072,3451190793743317436645345538134113090218007953883348425682484055680265,51426750328292212436278842958069681426518219046128157933872394,9367379064068630342418469586668401399028772381802966197515,472311234701514426310912434236917745770824312949188957162143917325,63078595916648802422985425069087662139395975208890259160868111,7700023915606543264524588021128865007250467214204697748752,7700023915606543264524588021128861371028275404577883104529,7700023915606543264524588021128865007250485254991485969682,939944325635564363345286623672956710312559237646951699,3451190793743317436645345538134104452264306037365165165242548505847060,51426750328292212436278842958069681426519546527070755018941717,421287938689369804277996281510511689573976094844662539289822668054,51426750328292212436278842957826183556828264503911992506885400,391676690946477403504440179303086938938520755922060345024814949657,766329989535017135809335137327349364958881478954362144,1393946128717581950000312178364222057358626,51427535046834561935787862595195105448115767447158187319797030,1393960088207983238584406569837931064599847,766339855072482533642847531176286917749707844691076393,3451274715279307937958366241952143052265213884143783235660879161107758,57052578250677588889703067222808272630691144653173287058711857,1393962747718402611441131440145103025218867,175075022299975605081329177116207807181543438640841957694619963223961574538386274444191033,10973295256240396201294110978278595049430066491,15659892200618628090050203787076925,3451287883132317922507766904170580594556783968641727369927760756516172,28485069869609223136589,1393944134875598183400372005309833203426648,1252388664078471549199548215571822820599129,153541493415269176112936487210817824091,60668188850260317009672481930575888450096408339390620427134305,421287938689369804277996281510510391499761460990145396689863320937,15543218856995393261139362026610520162136435352157448700361098213438807480597850006945,1246936170839761825498117982738331618649507,421287938689369804277996281510511851833252924058025930868369827236,51428197108845785094741766415290888140540731016599837877380524,6277679483799617193551746479177538897845504166553791145466,1897365583129320466443859477221084196943777855908643076797974545949466848694543871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 30665481898872853302032562207284082563962370626074912193226709909947350582508209918285149931978681429976348566664451909481076832463374097603298630925139387884509855065196968491057953165041957012793227640198858149750141967598401434159030381425046637274745194178642506076249657708420285677021911458051616633305604311622110221531564515338427238640977786538244316426945742527344608646738131629998195074734601141117440765993249762684776368505848555429375271044333301284018780970169288443153144970041076113092702515547060614093524267618566657180689495861072143107974754339071148263500421040742306159812448869121195531425384689106779061829202215811380701575985340457026932699018603067431894209744248410556577139245569972324052739206421847370840247613787264978211146453618884487549173002146920091885549141832894801858337419121547467469574318304026496664440913347199810419813474115682221264103303338267532500837834179128028363748447439945692852683508081251512479810014319906619181188523830323748938443461983319609001170755708320886720413005389974929415932194162085825473926263930349415128451955009690087826073686154793382783666469220700283089983828746756846228699418855491910678448978316565675711453506555055196137169662522841809531115034700722396059793824174595524545375702346745699447746691209068197570771088124734470769143204666091375228400592262733632977047618778779165365210151573604493797322216333472383320396460185513985165708215825159419750573605648298829019196628149518686842624147534728646180861692188050604477619714400133478923182534600595443492798184642433336540761847371445921334903205452134911753289054027719788747624681617345876678702981363076173830444455699530309639928127859180526197422565054657898088611102658622803982137923084801658928406387245309944941932677118286186279935463546265357181301383841196332410975595815632545367515646943709235337511651200141187467295902512617599527639268941648272292561423257915775798307664170328784674242034415512387314861171410325294995322096183807238410494471641514214696327965763962169199489764604723228683031219498021857010210725869833955419698873579405384004944588723726966429330317714168047449097484668900046698065394242757133991551073690325624472158109064526438123715838750028636639019558085054017376956340471880531386014526051113461531210057473177003979796363271014474004983263911391999880412913382123276286923227438552467290172101267065471407151989257247769866124914577275347079119978769245337059228847498742580120053450683480021032912706779167606869996692198232984122087596605530193155380113587078262214803588913106655435670029513970811471443678800478498162391843259073339609617747318501395069779339654510810583293758626913562836080226683671714393626486215350842332106019126440105268797655858961724363253860865686349534523940744796085965425381675117141809188199848633951022178200939344104180284120327312524436920448649738982159538625598028113264572159010644306799130910062040748606321091246388002304826690157336041491018296502460136181851284170565844112543491967682676675370422930897536196839588140250918189405922183703671696589416644628904205503507077274364552443808221888474808102002603402553195804570158804492231229881631999892783525937825237428121293500355943885152452264949586571370204947513723189469295377810521456118566974481924617013948598036405587909)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1170699628126124845279772987500244504553080,6277850106078497842052494099015574440316147183560621991691,11419032459223868433424187518544371189445207888,93546141175434701734834478264909238003894435358679,3451250037331458967445452744373296721203459961382359518807506690680796,421299790740184600515488002347261605984556908525280936312322828259,231611346781606117326191983000381216983313102606775424906670938860920134084607]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 67767781524752098745520605415882940707835783903864403972613063657283770445988196004716454183148507492103119092418163032925478440309012693527621661714432598372661884084285984603191922094112725286181541497853630414144737169059636203823462683439612777116179379914743513143025191807291667562672394927114542779875029623659096298745626026594120693512990679192814289502280134787449453553676804439876339399284970733881761288429573435345015956010910724894583519611059184060752616688632570178778205923964150275483770573205878491276944842827815121979131724181800718705766354043596199894725472172385779007873493750955827300998089034588551924436597214435549235844430178897427258242070143982097569328030830841504071739869353203385888421627934002253731657000406353782479898088491312233662116286967029566426323373034074074645733518564452146201806725735274491474147596558239661189423392666763251011110971529523330340108962517407470146833175536174540552783092460806220390695664042476324536166628506942698940116134833492184418703471528543659287649771167537484989769926565251750279746872141565886095759524310443580145348367054808344671272286056027101468119044264141883196062020204652806933862625467644514197481741336535329985643491092076613895066871231507414739422431095680594770278343473627319389099490903736593850261620115490245549199037527672332631587560346547576825658808301023207216254158416360318985745693671480568017506477030789645448190129940503442800678943332144513439318706948158685352330656769451987884249260077485254122512245941094776463436897789045454118839040982297423710534256570420608898564629838227445530521161021043848413774668667688730898607654144452264885751328282943042595604524119191864960764984662434367115847069312142661756524091440836227076302323967230206874982002241936533472054022646100993300468717959996431104533325601434146020182968493088665767845344391623998334422749085951126877320410971433684888315018651015330353123070415816669048384900263567592845462708541164740512056076898753982123690603225025284208857343474104652668086632802831074943164511352659525771565229504358685104649407934353585511042041510797454447104788230583118529836272587115145544756550478660536465259963900218614908784268122255613037866631122364463770220971097745175111178662615614405075571721158056960729938396656480386715372205591334824198911157357684731263023259634856722610732654048498276038825857389112917057255520233461027349674897267202867144590845073563851284692142048096078316523282931892811620215390350492788333586086487673225011664027850822730990813648863336119718781302711916149819890519957520028878022077265868468057393986662896078814190463960875874768715009644341893632063451254626426419353123276451155780823489362117449732528715230913367167709801401819967154259086218233669783494668161578904321868406974965899923379704490263980698764840)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170156843352673477432492160789763238215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 328 s12 10240 (Replay.Compact.unpack 328 10240 55675516585731265716855147738852603321912131755563088072527068897348034456454430588416615188915571103984861668089061505570398688005631701207798889716284352724380268194876534233065398317577366843494568578702401034912511670193578166378507463609318330301597315692616308144919799881588055238305250421192399906107940014592661736322080238041182109512352399613372263848083078684821634768740425136616697052095029856506188520058603702617142623899095432198324709944174092021517922941763937004083101362021464704443139942134666116119089992346384115167673848910202064450849247489979659286571130966774880472460325566400764542922879279831272249436895968617111019968080305878586760709890924549003395534465862934794656759084237364148623032605325295132978658440946040283834809573322473783643837355908271819237822159525275167158872205792589448167025364167959364688338772899875326538399115159359905980556622081659326612221156293790544575566077484108713028211254112297815884909927170675011419584428871696954393037132008600712918122987946302733839482871472075665592067018109008085241843955268737002993953258727623468872184688551410714171972988702626709497349763824452015870985252390779903899197406861696170787308046766016555071677543809784633368502223874390408501664131945464500078864312078425591400964388292654537689944933841329328256949151872124947382056378411550339345455361314783152494468805235407480882216985805239631946841835230912819701740079253683174645263853591017720742470610789712752693472317080523421504192699476250158419760176658979166558969568631855762308854900356079956010116275630784437810175371929230811779162368625182829689953894300946800530126742188101708725933857631780260347948263366154161669750120969027003902918482091863841534191363484992157561566434460)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437023230866500024104294003950286267009274104659318142926848 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10567
  rw [show get s13 10567 = 115792089237316195437023230866500024104294003950286267009274104659318142926848 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have bit8 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437023230866500024104294003950286267009274104659318142926848 : Nat).testBit i → i=45 ∨ i=124 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437023230866500024104294003950286267009274104659318142926848 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437023230866500024104294003950286267009274104659318142926848 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437023230866500024104294003950286267009274104659318142926848 : Nat).testBit i.val → i.val=45 ∨ i.val=124 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
