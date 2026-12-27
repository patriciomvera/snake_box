import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 7527046286980775231620) (leaf 96217938927759)) (.fork (leaf 18143082815497) (leaf 44532435656717))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44532435656713) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 28038955950083) (leaf 83023128322179)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 87421443301523))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 18143619751945) (leaf 48930482233353))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119309428007063))))) (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 119309428007061)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 122606352326811)) (.fork (leaf 122606218076311) (leaf 122606218076303))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23642117529603))) (.fork (.fork (leaf 54428443107331) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 29140078338083))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125906229436579) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 59927477723173))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026184060971)) (.fork (leaf 97318524510375) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715618958))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827363070096) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 101717107859607) (leaf 135802102669479))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))))) (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 138001260044443))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 68723570860085) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 1564735) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 1613893) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 6912925767))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 57729796874311)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 121510330785989) (leaf 119311307415701)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 48934106587207))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228697403427))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307497435301))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 57731273498665))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 61030211084363) (leaf 59930564976683))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (leaf 3244301))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178773) (.fork (leaf 3277077) (leaf 3424537))) (.fork (.fork (leaf 3522841) (leaf 3211553)) (.fork (leaf 3244321) (leaf 3293473)))) (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3522857) (leaf 3244331))))) (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3359035)) (.fork (leaf 3211583) (leaf 3244351))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3391829) (leaf 3178841))) (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539301) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3309935)) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3539327))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107233392) (leaf 16644104312))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10469212171))))) (.fork (.fork (.fork (.fork (leaf 10470121500) (leaf 11678081070)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 95667175669776) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 98966247473176) (leaf 10201194520))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436))))) (.fork (.fork (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 123155906297886)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 15033172047)) (.fork (leaf 16107823216) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 15 1 (by decide))⟩,⟨(m.bitC 15 2 (by decide)),(m.bitC 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,151735020720141,46182978195470,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,112155823804443,332092513292316,340888606314525,340889143185438,393666775060511,464035519238176,85771840229409,94568470122530,217713772433443,367281180872740,376077273894949,499222576205862,376077810765863,499223113076776,499224186818601,27651248170,27651706923,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,178140481753140,230917039886389,230919187501110,230921334984759,195732665831480,459649822396473,477242008440890,512428528144444,512430675628093,477242006474814,512426378563647,28725121088,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,204529834561610,169343313154123,239718501879884,204529832726605,239714204815438,459650896138319,486040249208912,521224621297745,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,32174977212080062009438,195736426352735,208931102888032,490440443531361,477245765029986,490439904563299,208932176760932,208931637792869,490441517404262,486042933760103,486042931925096,490440980271209,490440978436202,481642737930347,34536448719079703908460,244119770468461,244119231500398,543221297156208,512434432610417,525628574109810,543222907768947,525628572143732,543220758188149,244120844341366,239722258862199,244120305373304,525630184984697,521231601340538,521231599505531,525629647851644,525629646016637,516831405510782,552017925083263,31947657344,33021399169,31410196610,31408623747,33021464708,31947067525,31945494662,33020809351,33020285064,33019236489,26576785546,22281818251,3664450022650534889795930886284,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,60940718234,302267762492004626020765851,274910391472284,266113224183965,266113223659678,266113222611103,274909317206176,274909316681889,274909315633314,257312835670179,257312834621604,257308539654309,556419732115622,547622564827303,547622564303016,547622563254441,556418657849514,556418657325227,556418656276652,538822176313517,538822175264942,538817880297647,279308438048944,266113761120433,266113760596146,279307900129459,560817778692276,547623101763765,547623101239478,547623100190903,560817241297080,560817240772793,560817239724218,543220758712507,543216463745212,279309511921853,274910928015550,274910927491263,274910926442688,279308974526657,279308974002370,279308972953795,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,30507002302834934255472677865918671,3723878398533908715133967536337,35421856170492501987539,35421892403824187412694,295012731564574974149791960,309522645737434884140306649,295005647204103767823323356,30506011840789485172599468301488349,25962752021863695240977312612389086,311907879299243541086212320,23909610725211147210977,2416152803,10469216484,36780085478,38390698216,40538181866,44833149164,3490025710,11543089392,37853958386,38390829300,41612054774,45907022072,129756600832249,116561923903738,116561923379451,402469848453372,411265941475581,398071264547070,398071264022783,411266478346496,402469311058177,402469310533890,411265404080387,411265403556100,391704363136410020340699397,391706724319651455163306246,31289353326164871090439,33650536567599693697288,394124871286943072905269513,33945864629959086248202,200133935993099,472847183614220,481643276636429,468448598135054,472846644646159,481642737668368,222127925072145,508035851194642,516831944216851,503637265715476,508035312226581,516831405248790,25962752060549764190503219527389464,2525699939344351588937154498841,25962752079892577304348280902127899,101210296605,110874169630,37635807919851809476898,93181881081063554290827707446968378520659747344677,305892768649057683332469031,257527913381994995692802345,2079965361398734984301899256107,3179184782133857213496648732974,111947714863,86177911089,110876397874,3050432971794649084212494340403,139587144321126226558567657786004550357399794487604,3733767402735228284338795843893,114094936374,461828554846805744978694456,473913975381508598435877177,2476177510334555939557612818746,494455678061052546466844988,3723878398829110705291095970109,2060145022143449308805405741374,2476152119350389026210031046976,113021456705,82956423490,102822875459,116243075396,301056917940763964056211782,291385511383846930658562376,20771653705709708026163038458679627,461828554846805749273661773,278084965896596592349352271,33650536567599694778704,3268312835528038054057002471762,291386101679666085457367380,85080896343200216257398988732896514393,102823137627,102286266717,113023684958,2436495720376259463441191375199,297423793991242605182685536,309521760167592166357209441,308311653576219430940381539,28042366043830084112741,229723062631056051436032358,102284431721,3773395991840173693419877044586,696981374102783336584288512231770890441067,110337495404,478750269027835068952154477,484784271504135513069195631,308304126367774272855937394,2525627403204806843238224007539,27747218134252147839349,2535609513438380717716632736118,37783417958417406103928,309521760131528172886528377,3783299521305122794240196153722,170161387127468202615645079795671437696,470287788290532664729211266,105505984899,470277161668759962972721540,67797605706495997883648211980384342408,309522645683378482124132745,2535602259293131225968621687178,102283776395,309522645683402684265075084,24015571433298488652639064568369549,27009186215327559356814,3723877189608053071708579172752,309521760077484981921517970,170161387157184808187556202357419348376,461828407236833154376339867,309522645521242297663721890,10304702164991478401066422056653219,111948763556,301056475002715806500065703,309522645683343297752043944,309522645611327497235796394,309522645665370692764242347,10304702166201142054406405964435887,20771653702081897369456455469699511,3050424501049752422387882791352,37783526058004213338554,37192671763905632932284,111950074301,102284038590,3773381483992414502928971338175,4119932157671932372313973199296,309522645737421677652578753,3525797111177821447951515521474,37634727005355653272003,301050276302176920407773636,116242289093,290165220424088119545827782,295012731672674566863458759,3723878399419406515654096589256,1881880445346907620353327534537,302259054529800367040696781,2535609513438380752900200042959,297430878405763610013012432,3050428136091370625695795515857,309522645665335495506235861,2535609513438380695726400180694,2535609513438380695724521132503,2436495720376259463441191571928,2466273982050450724810612576729,36749283289814641971676,302259202175839138057359838,309522645611292299977789920,308303240906033336071000545,37634654943360616010211,114094805476,101209903589,2535609513438380711117683921382,309522645683349892941976039,309521760131528172617109993,696981374102783336584288512231770889916907,3763492480381408740881655828974,302266581756288516842918383,37192960000856571286002,37488324078818037895671,309522645611314291016176120,37193104116044647141885,33650104160455031427583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 18614599501371651550741825359078728636625148181159738506978757886239732424255306236146373897480245167606185085886818314498416845764809014174931831331674462382343359230098615001942052965902714354105261000831589472436153772926860563150246106865646672331010701462817494340489367418219328351077957604670719638681956283763541381831204818012875569311042069180057008535671721451627340586013186771363994787799250971725734288913486181698707637422842160046393290832301612422976011512731875738031600689485660084709626271038711531364727419257162320868891610488183817327597961465877067757684414275889956716941393204769394632474950463559968077383770474261227107067160468704392973609119535259775037165117275645564484842052969356589923021787037707848463103100808665652730131768909505568525422077270395939857999887284661224081602385427895869834422829959033353163583297489122703900236184409687628729409586690909289277733962588437333748509226682028403756953692892037368835674276247599311958413400601537403333867407692366594699552316748844666442938276770736785293298127288131086771477881159659930385951242575947806954831928945782656619616976872094204432737935081095596857973559211539233212988931966536257861778669399204484451398987414579400613857160603448016378531902001851212013658539401270540003454954231446479647929749261600820194102102641608298271560408865447651968826279601400589066825689461656004231236968585727155865621882875884208823136916770157138052348442860526164949672860780578630842058139104029192480313915724154326943710210633588110969526593642332130756866203278760033707391092779810285317416234942552610084235979107635495002357577630553486983964928428790081890471265634036963399045485598313233542369431946729560341348324310767275646956117629554576293500307496379269366154608696990239941832546059624365518538552529149514590377795288508162488817660996446006411271831262432978872610810270715584216360089562655108618618590629546563329328353847787995259326609203617330210277979974318101284791078233908798421296591272424674972231484955107952902548315381103288570671210765506124276652380257035715010972238267089417664722517783999861388608557205249302434170330365477525057939276607968352959243916229195532780676991743810212301358861231030994689993682884616435468919063208472993984167462768734181887897112123476789461143402719553763113939596336876106434183755306907668108637209586057103941132914608134078880196661990146015855550986237662004302711891522149945754642363973912399319736141394256525851578496650585099862892148738027623603566154491071298148780893233462453770027416011858046224198526529234654964597913385743693068144652830322521917030775435539859723209376635784457406343942297641651728102449101469722127241698517088281813067412886586999259143105957184231147460949190410166210378604381305560863323902804530402860266022842521591713277408770789618619137261135940470766065140472087835409843490779143395950925876466680654549682989154840672011334742479392868997745166723844130077859035918259618745115908655654926275099283610925523536335399418785492561526968552163525405710993744360895288608857194740010780951210078731253798815785565761122382740996193141578388634248312219536360470142624130304413427118607006420621912312544324615173408033547704055610748559988087378725525310613204315032731624128076946605646937183052795520450231755855146150776220676125574046822592509497354956259524487144329950559691985282123166334374696906761674478487310832934777770613411052228709800982959378201830467688512580562953376618883934713555249266710664844388514987815316273685957554386652519376884263657583128247233122336481697781811836689359880922129137620064922828715691717563392830180293382431047564868869920958431500570961734233240971368552116172916620763283424261057685109294521304844767290995737018947660166781139215402906438542336566842471744719854832719566361310830854210639506613760244424514115366007193908292905201327868132785828228506684003385497741287318828254957059584176858904597361786199836092296306792721761466257170864176093155585167910703148510885881578899471235336976036705328431910566302308692399082284361408633756817179034820827330478833594443059392373428951426620203100123607542760910912581092928520443610117983217689280904963291680697659206021832444292326116233606528147456483541019500473520202041256099319654930137854923993067520633030828017357684738)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36602664210315653419522,101212262915,29856974740725743986936139547644420,29856974740725743986936144111047173,696982703330798953933988280747377105998346,30830530399284500837764638853992971,301058836456188620449813005,84416119848346442007584596206913098258,24989077542822864908519858592584211,70456386216624323759461067773664432663,309521760131547963826410008,372358007887384040822149658,388074043542374220093329947,43204940494870398008804077117526118940,115170382365,461828554846790351815905823,3783298311641415349487571767840,30992789678531565930457468298039842,479948568225676996370371110,30506011848043778176238361639555625,101210690090,24989077512599129068293976579412523,479958604479581744309408301,70457359891139638563532955323616924209,3060266366442401038075685769778,3763624253738522702411986768435,1938453072505124126963317885607733932200501,3733752895034952956850417570362,10304662541229516724192954207572544,302259497341767518455140930,305895130246645672203162180,114097164870,1257898213499594034883698889299,3723877189608053071699988222549,3723878398533908723922275439191,3723878398533908688737902826073,3763492480676610742045980365402,2436495720376259463445486867035,3060318349957280364977865232988,253892933046530587658666959617190629981,102821302878,696982703330828645146361929322973008728674,25962752096817538850997489246409326,111947453039,309521760167611944681116273,113021063794,3763492480381408776077034001012,36749337333016075899511,257527470516024240295744120,3050424501787622185336264856185,2476177510334501825987165655674,305885979562621034839183996,113020539517,24015403004543193405159708329284222,302259497341767517918794367,305885979634683029876970114,571742174032912832430850755511723606807171,461828554846790343225610884,2416716485041508486718147039877,309522350535497504375313030,305886274800611405442912903,696967412583903376551116235834102146798217,24015403004543193405155310282773130,3723878399419406482655862362763,372366714822651027402134157,372367305118461386107785870,3733781910583041515824864039567,2466199027616526871086307971729,116241765010,30506011840787714231125196656087699,25962752021863695313052503131984532,163514598081719703039442565708676731543,2505873560773080431897114186394,34831632655246777520796,3050424501049698372594478256798,111949288095,2466271563903663596975080739488,3624823851101936661010415194785,285340734711801393967174307,83086648750900355681845256572353122983,3723878399124258614864468775600,32470161148251430589106,1377629194593440915545604265296652741776051,25962752021863695096846731642180276,2047375332365407684828060050179816663683767,454574999821002989960434363,37192743583977506771646,299836625972093283296219839,10304662526724178028491843487175360,696978714916565619247766071659951260046042,84416120135592052156078966266611765979,19959772940113096557003625862894302,297423793991242611088888543,302267467254038449236808417,188614860271684261275112162,33649779844097590301412,35420667275173707649766,36601258895891119215336,20284846164662158320711406885868267,23909718829193849737965,33059484033738884518639,4540129834176254705,23909772878986988360434,32321614270791040504564,256314707179050564649095925,270822406301289403860783862,297431911243254763545629431,25962752079892577412450068075025144,304672329250560597161808633,37191554706249824998139,3763492480676610709047746138876,32026394321216353145598,37486702611429177889536,470287197922664710911759106,459410703171527897864082180,20365421132186129965482570888614663,680637185043761743939122031412482794525448,30506011840789780536690616122512137,304684728561435151883965194,33060384698677232177932,3773396000105323967916474635021,85080734133502650030519274997690798864,25962752094399687247816819125555986,2466254643221347166923028042515,2515784337298990773598057009941,2377097571032919136386000229142,2515783127635229215281160000279,2377133843235266624492458087192,308312538371242875119604506,278084522940441686430323483,2218658173032152608243228480284,2387030109256473946003744887581,2466258271770738283597288837918,2515764992124405432535915303711,170161387157173928150219427905388024608,2278072040624018564600384328481,1393962083348219515827363953210204632257314,170161387127454899856350289872584315683,2387030107042054009225672004390,2466254643222373994235138282280,3763492480381408751883483222826,3644650234838908650420291539756,10385831803405642649075439992345399,30108185147923100734264,32173968282603196322617,33945143970446965805882,34535439789602838221627,29517817271173190390588,31583672463447323906877,29517817253581004346175,309522645737445879256585024,442485446296811935570006849,360275538129070279925764930,442483380261475680100225859,319167042135229309839872836,324003335781555780356019013,355439244482743809409618758,423138205676134613663028039,272040779628476411782599496,253902021312832249476518729,406213243949297436000260938,297422908529495076428682059,308303240906033340366492492,279289906697023172663087949,297423793973223807016080207,1257898213499540007081870234448,1257898213499503969488221246289,3723878398533908715125376586578,3763492480381408787059264885587,252583825181264243213455123227094586197,493256788495342665231176534,493257378863210619048629079,4090301396164705704361229620057,113023030106,105507099483,475112864947218479671546717,475123491568991181428036447,106577564512,106578547553,106579530594,106580185955,108725834596,108727866213,489619974782594029768020839,489630601404366731524510569,109799904106,282920816586768161509872491,282920816586768159362388844,282920816586768155604292461,282920816586783554941096814,282920816586768157751776111,282920816586768158288647024,282920816586801147127141233,2377127796244516895956285657971,2456355958758781233551977091956,2495970040015913402349822808949,2317687329478804772491765748598,34536232493501968683895,30255578934535570723704,34682797512225863111545,36602663928806581244794,32470161148247404024700,20284796639806441709928708836299648,454574852247070182097589122,1198451700629332496592531133318,2416677798529620899475105158024,295012731564541987458782089,19797969280834683930549271726265226,1723408403692193909041206793102,291385954105665107338072976,388084079742198385351594897,2060145022143449308805405610898,3819512132756706196,2416735833167861145145346495381,2476144861072528324441068770203,2387034944959824477513550009245,2317670402008627025684533744542,26043881732822558899625518589285279,20447046011897116604632826269275041,308312981777792936201655202,3773396000105323926129932506019,162185370066125326029101556459362980775,2387034944959824462117971301289,167502525477800362327216208234809529260,295011698492852656843920302,1377629194593401295419422526826369738511282,27156778182317086839732,155536227646769579642156153874609476533,188613679680063543058404278,308313128739110827594748856,2476109802223759500195002422201,93181881081063554290827707442245111251893658457019,2436525944407211570107343934396,264782796933714012697236414,308303831273901288814613439,295012731564508993519981504,11151717557364347468128461730841824816100414402,2466254644403037672546587513796,1388519560130853821529954436256943968490438,160190797717480926928280161294508757962,696981374102783355927101626065837685740491,19797929666752836502499743209001934,2228558066273847025726294823887,3763492480381300689674970960848,304675872664733013758579666,309522645611320888086336467,299834856075418936533095380,696978715322273223973710376501422668944342,28883389355890008650011861386040280,443691420259010822885675993,102285611994,309522645467100146088776667,24015403004543045831202720606360540,2238416850724273468736130880477,3723878398533656513547049145310,277153449228916991009379161167478526944,16770857370669050256152377948602193532389823459,31583672470044662272996,2416730996431510964296309412839,3842681951956134581177951196136,460609592719251970575700969,24989077562165678022353925388538858,4159633292952730481638818845675,2436545287220307378776486646764,2535592584787124932813792482285,279289906678997778231399407,17363723546047939931266652725711856,2218658173474874466012257719281,32173968282603196486642,34535493832798366831603,36306615475246240863221,286549955535098258517791735,37783490024808610927609,309522350535433726526886906,305890702469599640033039355,3060328028448395935792596390909,33650626648388334130174,3109858921414632362678089487359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3864758391450434158844328334765240271894994487449832194675563587907790633973246038401934045674267012348743702408231180880423030439195890848726041979093950740430092941324770953811652378828142313597664084920187096213597846196379811919948045595734061948252881450295060381612781988878059485539607858548898692701721160180902929271227194598511289648428790309400766419098048103114491650261588565954689466913137369285809070033488357913548146419652691008773615829243185268232639989182130075597919789509991813738536968546985551985966495489357974532885213574204448480694204782011660151586876673271525056260138882260124875839783883147961111960322720135204124577881642097459676554052608374090808711858965943917923783652202317111835097852416782274378718433154479957116335666465786681340366134021455429500532974871220857739115923154301295641468345073071761244749850373196199131489542525315404555079921084509430617217568684178675168474008494619755774402738095020694899330836176011493255255003711125591865741008132407342735111438220156562247573319379121731614138961556584626604629449770895127476388839342833286507628886400004671191627742570755259605209177152488153687777608868516333480022278374410045701838658737562082314881245947641905174643739443773859673739299420685163118837218993111324870870330355900524034651689531717845677601465536470942391941360808327418945195259031891041509621424565699393954867225655179664139832594698798165964162128030045049875837730788440841149828479059065301339074431209154324659110586785618440585641760692656786703358101034886222814468802429569260721541717509506340997886769523932356293396053645416592957502269290807254445991098807640711897427634985237324381358717020016153788880799326381235023952810403227794544512940592161243293287872938052551124893838828335542602491990558617520565493237813766004453521052158994878781142371782169887617838387756066065042207866969186213467918807734638484765958318182517821276609196156799446182057616743969251869861196405932079105229577616912223776296053389033530711757553530536577662139852715368960219077361498207490682695922334838584891023995081394106031669443422198659138966758354898075741006365463944970761106427933361262078195789684058401727159516885114131733287274503010872293925363950503588034585835434422917415570144915530481942462730270317923381021858845996182180786164971867276584376445664680292597434749551224402330861283539231909786156091392461640289711206994990768519986537787641464101688003317876058774362453614316224115684750819918718102097265942260924557034640096424393874531481932268924296193481604103503990401493041144244298748787907804566355197360065463460258285913693031661978703425318385629465016248205077162944341752111360976503834680453184679927450527833976380174836572392389662680919208506429874798602536067267400050961054997223973102756003039390481376194602564662180008417681242531753151050181668460172163322283239359807403770551892840603349873183010084112074722823556166463519660581466784602598737145553476158841522644070046542438018078670555196924471339558381498006666412367714100892065719066775977990953444017530491912211034105121314957505143047938909664002341113080159654705531464267435104512726112067690792284967153679427247299012571350432636665195090921184584899657517630072080089280586725775349434861755413130971986688992775220969849470105984069289941294975622778244562047402502784506606354362287141926582306705556311632388009277194425770188655841797648290908871489643164762457249325286365068007771662644895316338081177974477578824742510609928601400980950707022521935333021940279820544469382436646572666423187911693130574121958719962194053183062211606583386645324650277057532319406388682813249946425775637559692696200301950242803901825499468529918729809512147270404791961446702680371261087858496314716052195627794248295010310230938214956612918171606055597949839591907781840494234544341322702827588704583624963615248868941573582375865312212716097042698187294937371250895740801507383337228226332939106318299930737666938956628007541896447341625670)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37783526057994817868800,2292346735076584550212145894468149568476162,26043881727984345999176293940335622,317309547632615659758158690172641915485339541842367499,2268127411667122595333709861900,3763492480381246525530747343888,26043881727981984815934859117728797,4107742508908418084,18662045389798590186025207089468454,295011108088942715088802855,2218658173031143797527308801064,295012731672674566862410796,2228558065830944903022669632560,32911838036754411623474,2337507670653596706381431477302,295010370201160965587342391,276877220776704463463420986,2297893588806168727225953850427,1388516896887678726222996641882120607732799,1312271051200812572689651131611051885204544,1350403942564537833399225782042702287705153,164178806342230369147424784305559049289,1361255759516408360197053730528824851633230,15172846946064592977805315045987410,24096770406033785638477357816878167,696978714185903634628921937929201616295000,298634195532309352269354074,25962752096817538851017280992875612,2436495720228595419067758449757,277154422952952319775224271699652514911,3179184781248089192591434486880,32764840562511371801698,297428959638095568348845157,309522645611320887280112763,691536856150918650112532729344155108447357,302259202175839141010314369,24339961177119318538449313496077442,85080409585228759254296400410623382663,309522645467170511610942600,25962752060549764262578405214033034,10527198652596599713235415390472201395166385293,28042438110221288936591,680641837260320210849177688211651086849170,4120019202840044132796371834003,3060342529211758617482721498260,1328622551013761494998710298979745791874197,1361289658887129437629985866436475190383769,295009779833293012843762842,33208084954392925541532,19959772940112653781115855713047709,2416720116099134423836301366430,285340734711810198651147423,85080734133484510092530887390011888802,85080734113695610434880810926969328805,259947093583189105867265191,1328615239529489181624257078492144149075112,2476177510334664067738701993129,2436561009897618968197820126378,276876482852898333780481195,309518217906306064357266606,461828554846816746537981104,29856974740725743986936139279144113,256315296249730074923406514,303475950225690120426755251,1238086335986491268133580739764,301058541308287839143498934,34093618750726335108285,188614860848215382859584702,170161387157184803759436836566828192961,4143813095423579330,25962752060549764298589608973472963,273244834714925284021343428,3763492480676610735434146157765,3050424501049698372593137063111,168167626213903181131345639724951934154,3050424501049698372587767829709,18243686561005654557808087485114705637470835922,1065681701128784267321395332142932783121537472054203609,696981372966780223431342817348940668376285,24989077562165678022353925388408030,3423140386208716003,309521759915285021760066789,3763488853161210035830299432167,20040902584573217726409714872489196,85080571794990405781694210867874370801,2278081712620871291992487630066,1393956101173092447338212179355307548218614,2466267943767591010989392139512,309521759573011450078991609,10304662541230549831941871387677949,17525824341162468728607610947966208,222466703393909317098968322,74445774203715787254945616538280203523,34241282748907394602245,5709671416650001251754816520731342320740635911,2535609513438380730910772794632,35273309543754053522697,274454203490631046900323595,3763492480676610709049088316684,3723877189608053051911195858190,10883945258840714307844104586024252085280445713,309520579431856254428026131,2227012519653604516969650643044061765899540,36602664199287515419926,270822407868612443466765591,160191122354921565875793736401976956188,549939509884731427354822205739844720661791,270830820106540948193809697,19797493857452180447155474391045413,3763491271455481086042254513448,309522350535497504375313706,170161711735163211439886749744585643309,28558900518836120726619945607927086,1604558906218305766707298178352,305885979526585640750290225,308303093296051953671116082,23909790886787887797555,2535607095586705494856106382644,44214974365898902536844484252674918008472383722806,2535609513438380704522493203767,5709649621959030277442704766348045897815594297,2416735833167915194939288622394,261151591625707115130426683,44214974365894249751705042562472903095274088568126,2535609513438380717724418381119,64481527938966921497869624522338571712732813491945415402263890,2505873560773170629250093290835,309521760131583148199023958,1747775317402065271117677949745274446714206,5709682287072412713669700215611147825574090079,2476167837747515529981718926688,4120019202840080170391631828321,3050406367162404153156858975586,3050387024349290319090063021411,2535609512847994848568916415845,305891440483358999166457190,20771713134087214659384079620969834,37635789863667294770542,34536394557122156008815,36306507388855183971697,1393962083753946968700809828718142380971380,19554233678300153756698561294374261,309521760131563365848552822,166173459731331928607828339608989144441,2436557382677474330519436203386,297423794045288006176937339,2476149696628070683185024570749,18662085000253069805306920808879486,2228552017806835285576793920896,25962742176372263129407868882032002,2357267556533595338971657311619,34979170576848733148548,196734912025631659155565027779706819973,2535607094700991528149591102854,1742394604828461926028754881976698865063303,25680714304861597832585,302267762492004611255801226,275661652363574724636480907,305893063778893483495560589,4413800345921787282,256318840042486368486102419,11374665109683054191172296659580988846609667479,1252388661319736990660199938213512211207577,295005647204103770776638874,295010370201167567222085019,17687865733289146659803410784458141,257528356446190115056555422,85080896432399606901774991719746803106,10385831803406085208803622436246947,3723878398533872664338930374053,2505882025615091047742397355431,24015373314535170207209913720804777,3723878398533818623342425707946,2436545286334863663240038782379,34978125583382422361516,149555675508627120747522684244203804079,25962752079892577376412470936081840,2069166696128345225447508863867476994954673,307104349142302925967627698,2387025270895963620950886192565,2525695103493445145635467236790,217629079942488143663764919,277153205770623905612335743204943074746,270822407382285270320551355,270830672082147016885278140,2069065681615862216261681204171474283140542,24988770503469386293974805406062016,81849667454010906777416687803055242044370350970308,1355847134777367443422545410804162556204485,19797899940475415060339222150616522,309522645232906367321216460,2377133843234203759587235861966,243021246520722781740602832,1034583358044311657611519524814524665927121,2476177510334736138526879454674,17039674998013049738214102396634022754804241875,36601078573765005448661,718434751326177087312998249766098600907937769654621688,203425846949915179455323082218007034327539451298032734050228908837440675915913854315599359]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5686498393323284337120695214044345611183673528430421781097399206430208969311350889511930763449041014198442041722914997343793897319478939935619109006448748165911349018327230370810316252531514048698083352555145368094201939413719479540557696054880143104900170913778961353008207643600935505505571049588266780994285314151790766603645921196700490966049180345320495708426231574356900622363485700201800076973265732163393699469037572555930343189875315355054076522358912108752729288137906440270125540382847751847326256306801023038212430342943122800426867079437405069504907078463630693771704131937143767158025099622909316055275350067019575671397608218553847924510946206945841261713475797143840052672214743234780736140144723088007805557544524702556252010284109581365063950217602821250048095884978367695840857519424567874682400858263406560769905565332807648780434544197861322664698688083024316188681646338700610694560197736209953618559658301147716218170355882976606772226092482614547355455533577329537028861084482619853680691348270342859695867622794975426839347879484488668159003656644261964488838715914655493134550207240488295295394946956298867788803938247720316730682119983088780974374517748430959411063689036633594013785543571343491829504677030592682713238901296414440692794307129672153922467380157078114311657812530930294557621165179044069797471971814043273586508027050038865536406988932624626746914354701950794176036720064317929204963766456536739594337184514473736775640300531006415483924300038767005688967552402078274122023839342806197729561153054026459234641426843806453952283851970934553937234247326368489394073126075745247066342480515226002569181844747178647944628727702240417402172310883021821131305393034718421851408834154874437571223425838075479545934209819826750403782166922188241122806718439073806577568304599258784020895537118464634764959983068842794355127296441658916049247250132620130249517868647065865142307494464166719756277290840580618311679396020206270194980758128087492389536967577231455755274926739603882718851077132799118534724358811461909331052087565039964211501958443656283237448561423998081309491375975957190102097075319952994316968547763267447921835233833627431967753132674574769530532645177757478732159363358636062755481358355631507253859206342172240732894491800319741866322550027168530012443642725380846137445355594576079756282159755034367247618530321099382374498033259683086313978986466608894002280181034447461191117186800668164277531935677788602176554012242882500860537149358787483511155014060629224085149660024765550555955383878140010464713193355788894755823151093762351313215880026193658539883599288049478287821258764328872978384173575657730372638618561688072587651858680346318609443170343784011930325808651573194464987471868425782788242207945948371289200515982015987503996731417093878418368071147018129374664423802996784681765984322774272758633113434182945964440809258274039646733722053596005572763595077730892190198576904851111497774196482880932909812872835284863346995258826360374416074672304634719098781081530869984444918771926617814978883298744071928390684192310765156655572663668154345612212515940519394438499243063019907411664056991210353148003619805310009369301939160744687687509962439297160232688574741872017241192486524523777670427643878789406915139917658866848059050993214220578096987956737703918760580240934401155002579502375767384479286784755709991322304854020959442897236729281194408587117254717276188385323719588803178469626943630911233188976064986818961337067218493630292055230434934558196665609686885371242754644968613875550850128388114940502811263987192221604542024636452718)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533818590357076350525,1372183347169914168679658372886606579111489,33797822254624552359491,276871759909884328860096068,37634654943364911502917,3882326258719940343936451810887,32616690140372225660489,35422018535405181605451,30698553024673011177037,3050406367162404153155515979342,2297888753102746234897924625999,3791480618622739912361560229512117610693301844,299846662153929443692811861,290177469963009358474122838,1339510922952173453306997848853426608150103,309522350157142350796527192,33945143977044304172647,170161873984468820345710939664747959934,304682366351142062699189906,37634745028553745438357,170161873895337137517181594061725636281,4017553956854798060,170161873380352871657843452785860679414,37488324131594596030202,4594082886394812156,281713661888771788001646334,37783417916627104863999,37783417958408547636992,31436639006588096059139,2387032527107626828289685722886,1604558904890050121407663052551,37634745028553745962760,19960278086147424687326398017050377,442483380261466868974720778,276876482798848542256011019,295004614078322860752017164,264782501767774642820323085,272039746358481350119560974,20041358196073042856597324762584847,276871021877967608932833040,151133585935835589569189649,459410555597586292834473746,309522350535479910310221587,2535609513881102575493447620372,309522645611327484350404374,309522645521233511772428055,459410555597559907776632600,459410703171527889005483803,308312390563164690628417308,279289021235282238562309917,454574999820965605759784734,1267801733813949090692437677855,2436495720228649453464509323040,1238086335987392014447333906209,170161387157184804202645089697783486242,2535609513437822187798076266275,162181069680248262223097648416061003556,132938216022349793812399602693749741351,3783298311641415384663353431848,2268167311384726566704895465257,3050387024349236258299932612395,10304702129925102784113584255571756,10385792185696870026159227760056109,33832327020622881016240913838642990,10385831803403870788840456084297519,10385831800987052239343518724790064,20284846158609854566378692655388465,9087618921352024811390322480584498,24015492190628864643006710911538995,10304702164991035931339861804750644,10385792185695836269885367168309046,84415876746671973370733302711711668023,249923746626636680276808676727407646520,85080409535713576568276696927619389241,84416120135610186781315010644698666810,83086161774936595842370646887915394875,169496691514600756586147933799960254268,83085512698250258351621328679371315005,67131287827721168169719828957738571582,213351479175056795790732156204454549311,696981374102783355927101626057038639699776,305890702577699229794441025,691534197289090749127813928426111381804868,305886274800611405442389830,276871612173769171545462599,9317956058758073430759218042018397655946250032988809205585,5709453598047630196519314090189965456724236114,11107099728096437515142092564748812680227067734,3723878398533908723924691359575,2505877188731220968510434711385,20527680415060857978784410135041882,309522350283243140362934107,1393964742534457030535913208827894083491677,2535607095586705494857716995934,295011698492797670254876511,696978714916070380360382073191302124803948,15172975706336231232647801678468974,308312981777799533271422882,2525699945690716108436011980707,696982703574187846202461666431055875577766,84415146312492507355898273542662559657,37488324114002409985966,126291913823752793164991531313525561266,84415795537755828520043403888373798837,2268180609716298261414101784502,1393946128230744688716132845756697904158647,16552139934422512410727821809162168,2139382856949714265776266057658,10259567954076958505603397218032326321330067388,1393946128230744688716132845756697904158653,139587679539010991618061380283449617961382667720638,430393531643407235837728704,19797890041790804217986280237176771,2476177510334213606610425714629,379621450422038109479049160,307102431437614166920009675,1328615239042711351136616988286623524198350,1377615235752155921332824572022193742813136,281711742526668196734179281,308311653576219420471171027,309522645611314299606603732,37783489987422799665111,2535609513438380704520614156248,11374665109683054191172297397450751794991732697,285340734711847580704872410,36602663981590121453532,309522645611292308568741853,309522350535486500937537503,3763492480381246611295070230496,276871169560024181851690977,3733781917667456036819493722082,165508034357877941549259241934612731875,295005647258153567937763300,142243623358559036933178856410859837415,631635859755516942799583328910709858899944,309522645737434879845341161,275666374730057602871629802,36601582976923270944748,37488252021223999969265,35421784130494945859571,3179155757435102593695609919477,5709649626614249296138148410325377285687842807,37486918810581583501306,163512407106055497606972960848680130555,26566049797667009370108,308312981777786339131889661,2416750342639168027689717209086,2416750342639168027692938598399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3753773249063097467150670750219216381899052227467132428241671788859665481213501757782638489233869152970072876719751583000238898438710476729909760605026764124759046864159397476509704611272279898111367470563546149188368543276458366899889423008824871261856605780713104358835065662322673569692528937113154629566072292824534195759086555417906228673489868844771175446166577999854464643090881147712987867041687059374445411645232344355934594487043580434475016344491939599295832126680339143145409431762770093734870266013735367766075397391025321256642218351068242191625271794773263550326063284072860549568893797773747310989889832073730354348961284791553130800747700608708028749660819181434836305509638827678177111346368113345867358477478796557756360738394531503075111743889752364049182314718719902857299834205895426721989417429235967894813098187870786841574482075270038448902420293889713841010216037260192160894152958014437272371027102809475652088035547507628279367220847970537380138573283412618096190024800291450342458445296634096592458684164514337932385853005122297281390982433598103947125665210872532311027862370695903102219205039170182746232839409442018364036714264243733107138571615041951763706108798932217634183327552675531394526337319803795165963255687099560922434278959906265795151606614180757880682196816884370581925368593945114043344692179541399038730716789967723951061317634929155530092640506674478002281944888326854992105195633055861595660669193663436474650933100301874030862328258417184323323488728718635448642151025052221790466355886765125434112726377972983042920845865548946842091340591050798987868335334914683999417577273305131579564274898471814483147632526942571044971723055270597967524741573440635208875418257630800136176567817521313502434526598953185540051205364822605992063554007759522429815762909586502352061749979887318441066073220702571043968513826509261613676507466593904560013422417717164462913789744613130618078627032696528759249837266748387408213235814938787477565984067561060402072630926569806926579315953824034996739553110502019675689851855651391287410218022004396936792197551195455374287971908225707232371277946038758786137366573645202343690538385372315651782069407554183383146117811812265152674762510787647345226644797439599829419696161953428848622493981755933560906767182444203519106794990246627887198213519365992935567265582628745418088606854362917759136523626792495846095839304076473269634846050139382174635917287162673122894221763966744800109704219406236388417677657000278362670705645973205538631049708902845145692518349014596469858543797877636367192437223840047904558103965675654592846080402029387235488878355358084040261324532415448885759826326427438928185352918660851942240096598252730066377596007505378847418346540113844695979764105328497586937580646165987258369013762062102290626425040296659179605457462120247224156999169305228342092234081987305478677298692902955930325381905881036619000162361055346360572371933034364054374774199519374817816056258531173444101409789530527638356805898621622966645380905613365570623250480910895522860439234847132846511311986961393976109201974036716535276082085955180552747170134151121451597132799925254710531784642068658914696013341878133081316576669364486683436008076471173472675878224358023594617506794473093355106144597320578332008742086369037644612827798658946311203310119020296714276317770616703118926892029315511074560385136762214606362245253490147648)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [291385954105731089848113152,170161387176995471165695958634994735107,309521760077484977357625348,2535609513438380717723344640005,2535609513438434796092506740745,20771713132869729046109493878724623,3050424501049698372592063322131,2436547711122496689609221281812,2981114375553048459934852585493,273244834859060263306500119,279811905220486822755186775288039217178,3842681952546502449131768649756,309521760077504764539869214,309521760167611957567559712,279812878904908069673603906664735578149,309522350535468915193944102,305892768649057669907093547,10973219025011673613057445697631738572217096237,309521759915375181712627772,253902021709162212166834237,36601078573765005449279,36602664190497865635906,284129004662733820374685764,3723878398533872686337485445191,3644650234838854561046080100426,309522645737417289002293323,3466385661141185776982508378189,3783299521305122741461758974031,191033303629931729860302936,2218579583702166693220635777113,20528254874854692134255525893118042,3723878398533530359980925163611,2436534410725430152168987400284,84415795567535306647334745246839347295,20528175646692176843000450621773920,849412585440368900802466848523251121002595,3892272080959114297225393608804,4011114324730510803615709534310,4040824896299801541337764730983,3921982652528405034947448805480,4011114335356952414740185749609,3852658010328423739553097848938,3892272091585555908349869824107,4050728405987642972412481509484,3931886162216246466022165583981,466970969183214258559837931940593794461408470277232750,18243686587591431418082624043614464056018278511,849415244220879029128342661379044401092720,57003961191643238010352852157888464634633917700211,103688871290144790111308341024348051574,849415245194553544443146553105021904558199,6958513139126598181903083223097701277492254840,295009779797226828402890874,6958524029490594052434101684971610074817697918,2436487257009934314915255261311,24015492194255641885658020816918656,1198462580961709028253224441986,308303093241988962637879427,1388477019642038119039463061381837851859076,308312980876996044913449093,6958491356401762521767549457091928376370993286,297423351251339651318585482,270822407724497255390910604,191033302783254999914649741,2466273990020326920764349257870,19960198792695831695346800077248655,2466271563903627561578576091280,2416724952245188803124070226065,309522645683327902709422228,309522645737393088470423710,309522645611279106643564703,31436620943808122165409,257528946742000473761552549,2278081712621898119304597870758,31436566948994058131626,103686598897603809198485245472714922156,37635645818847963879603,37193103907133142898869,3763492480381408787072150280374,18662045389798737994164977389148343,696967412583883564673603673563082477541560,24096770406034376672897843399366844,7449145875023738987270514513097341836148742334,1034566075889628501795970673167860230920395,304671740017608549830269132,17282643431280419404746526927558862,1034583358044182888875039205315205367994575,3525934928721131401684867750096,3525793483219698919139366246613,36749301304219057395930,299836627539363550102165724,696981372966463282975253967034955984935133,301050276284162521898293470,31436548934595548846304,2069065681615862216261681366424210197321960,1742414544708771805311025841775600055752938,1634276720863646549063301470443,4107678717906163949,309521760167611957566511342,1257898209219372878658545162486,10304702164983951516895837552580860,1383027183804109728414181303847047152998654,160191122354913103394209757267808360703,1393958760278249887178221021078019966638337,10750244244124115613545492433071956251523291397,210376115320593132181920014,6958491358395361057160304187082307336793102611,168829156730813002631898220388966603031,696982703574217560394166525173456816281884,257528799204034895367739683,3763492480381156550302202992933,257528356446190115055900966,302259054529800367040469289,297423793973223808626891051,20122586822542685313593388487678253,31338430794094410944875973737767286659651998662396132132264242,466979008825040026677786605558324281185314102087391550,37783526016212301486413,2535602251027890870688748017998,164179212059802700133947445797326821712,139589017583722903455449925625923516366415752796497,256315297474860923352914258,309522645521220304209156436,33207976850400554948952,37340155633507915405657,33208012896797813872987,34831578539479455078748,151133585719689195734473053,309522645052762382226626910,372358007833314454061357407,20771653705709708188312404438686048,17363723554511601188132184616999265,285340291827831633759869282,1393964077108608153166794202442352816953699,425564321925098646422985060,1267801733813949064304158611813,162184477422205975480544065952685103462,170161874024146974818928713785924262247,3169280050826692272139925952872,10304672454427731124352693495109993,9817805478960702433045069677336938,10142205125085246017967721440156011,1355841817540865734381934938523191705737580,1252388666269159973828392071464449330780525,10304583290099183026836451752188270,32209664899880449968965264942963059,10385851610444499300870662751721844,20203696703488673520364641367890293,9817716331555491848114816317954422,85080409446521439331226377345578441079,84416120105873029470470410794578516344,85080409535653122159773757137777596793,1393946128230744688716132845774321497282939,658855790409771905004532527396740156856700,153551436710386915750320543,20771653702081896955120884990744992,2466261898843615266239899638178,18256159472128042125131809941232036,1257893376614931234149139487142,1372183347169359485695486035712708746975656,1219655088395042812398844362936744595888554,112542584565837921279764741539048063485841340832172,960859872355598649622174636442047030644326957431593392,466979008557392943422764766204135877697521478212458930,1393962083348219529120825296243484200409525,307093723817714255209830840,88063681319885046007711031458710537396011471346106,270822407310218864888682939,301058835699517911549024700,2476177510334555939558418127293,308312391463996776758843838,270825948634668285612562879,37488252056408374024642,1267801731894731082500184086980,1350391974319635105628897405015224504064454,155536227834967902260212982032114784712,309522350427358332196886986,170161630585714125146778825438753397195,85080409486188720408187519901994621392,1393966071762314178256938989644094079113681,20446778557612594255219891671800275,1285060426521840917223159052494453521684953,3723878398533872721526152501723,286547594045645034651261404,1393962083347763917621442689770655042116062,276871759909884330202274271,167502200929530090801243688399400016353,276875449258699078823483874,259947093583189105867463139,217632033277264906562968038,309521760131525973862291944,30911660040108546434440618560199145,760343313363881092436545800578670798606574533475178990,6081505087695667899450949588707956542757366247878515005951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2533052862984793147356328582467110722258167418005744603949579625188108400088721772432422167810776756075675298175441677291734683969113527568844906688323650222108730921130486788240865953270083168871763491217905439799248702987096615921835432214907714053102791042283922938160564362987835494605161711179002253975247155545963747145244491141585449265322623987998942349234150403122392824144606353488168380000373718590861517174022640714333244326297385107830060791536328210757074265657028865275861763091463879363979546145933739221886792863479668576088321501687964935923551049227307087536011673205652031815204621925976424340768551576658985169267673424759501348113511972940467364802618093122017201365936474976480693700890400872079831758442318055242733037558224301100959257608308313000657645941314736116618688788845438192618918429714048675713936206122584476695309332740327344631772399362972765498350528823472068152321506828884834843771338425449881206194231070252188771676645707835891784374641993616603822163011924235316384117002238852365992333011452123898574781094779768227997738731935387253943129357693198258300939216897390423823724658328313939709357380833626693774855554709492325405402409966798985784095774557346455203674922046732494675339609123114054369244045820652201392445817246588690721607294193032665249841853761481552367283022455678811955635342104711498756041414408201901588688354158838968287404799204589852440672239818375701668938436483991990323723066403883826000773586958135426880415775425388167702416352711441101859393499805762165547814853869738473022633096047652152624990566683823706514029091730168006706892484865163670906436310511282710178554071822264231045098344405733125197671708922722986580844444653224694500114495973699487288646663904938779883610360163890037508379770880716993631372908180260606680032942657095138006736724553047558793241814816393069320273898986775450191824812746293918887734004850633908095273552859743887965516590906361604087306028342000105553061076976979308734302087638821402912273933447755337940225997786885221118687817167808557664502152351985534202952581063254838542641657413177072619357389112782069194167318843115165968687028670760863303307500244469777564319208204484317035280614117814594497301816500657590832983655524494018629680322664649217717580914035016480115496750323874934192085226971005889660770386077844662622111840222009012257165350713789185886232614289096402297864540492632023279781541068960302453107452646459001941478445165314787498695145195794732803750911178600532334109548837796719274028839265846117825878653695623704120887203616693165812882550743229883727299738485542734862055691486811823568360620601740399650435260970266112690109669780461507800047644848359058983804599082307844066116079675046617608971811381956288731927854735708395045184596301478406358492080324288262414512110021658334866232343822856571507899460565118622431684951759635256315934338923798703269239389413559855702714794780052906849356300736980520110786429245099756496307053741761264384789007559920606741529651341993554194882767172792414228786530022462032684251254464646804868418699790284934597409807895646638809282954385936147121746621400451807564287938302673438332401353326619651124088132349667739168921169907060570059866406009110780984746796627424778204292814027461012637466578787790088699134810822336564378169226050188061943660670773253445638048793760336559313129020694049832873434897308827547207683527490929767876852810478847895781986144530095110324793843807425740423907602675425277468222693018463386948781675690654806991120876290416113742244533104158659609050376507447312769030276048522319046842881968782161847580860510599071273122539475040983124677902687969381048851064141836382115979869708518919562117990934993961917328310326814848481461982924132499175217653269701992923828)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11419005235305043135932224717868835207996381724,401548914379972906466855303982189423863069547986220935407662406178,2525699947904505627032187017763,166168672528053819742415013560416148013,748367767743318780055098886228619016899431696357857838,270825949643542774012484144,20203617475326897377929993556728376,165507384894864844945265952432606911035,257528356446190116398078524,2416730996874286876269943757373,295005647258153567938288191,5709682303027043301730011855023843929941482050,37634672962157171808836,2387028896198043255503705381446,308304126439840662987020871,2981114375552940355938724452936,10437859560849875397141090361725358211624475210,252573441607618231214372233678394137168,3819448341754452562,170161873905285388086339958203212503638,10385831803403281015463050269530715,20690494353107233696643382552435292,5709671416650001182430174320750046927195118173,231604941448699709517308296957816269285424286381927463918328806711854157929055,309522350535479910310222432,290175256083420963406748258,305885979634685230510119523,200059199197423565285722829818145577577,696981373372061950192127880814220390210155,37192959791947214527085,37191878787283050469999,301058836564314606005328496,17039446328262478748656704012184616183400798834,17228484527180135032897266114083213329202695506768481289583218615672248961,2535609513290716609567498672772,2297888753102746234886381804165,2386991415808124235677608483462,305893801810869588326652551,618741051983561578488737469633438086093327823807750568452659813001,5709671410667825758235521492866316734339259019,10385831787681637027841510403775116,1393966071031850314826349445111956466703000,3723878398533872699523302988441,924942008295091019492295063761605515922660407019510431,302259497341767516307954336,270830672082138219718515361,10304702164991035066639934303804066,20771693254502477122755369863355047,20528274684314352480884928457841321,18499102658832936652349835133721258,167502525319324692124102191981284432557,20122408518064989369167820253698737,93547300786961106501940346174363907552652219521951,1350403942564537838235371818387785034734496,168167626293144642125350187736642231201,30506011848043778176238358417939362,5709682307680071572573655565394289879665318819,276877220794718876200475556,297423793991242609478179749,3723878398533656513543022615462,3723878398533818643129607953323,425574947808184233476791212,37783526051396674100142,191033303774046917936159663,1393966066731850724624743742898988655713201,169491742517500391765453805984781573046,1372183346196477345108314239945488423230395,152214456206952561939174475619861994432,276871612317917347922942914,93180944319081497577193162965064034000195044645834,309522645521136743473454027,3723878398533656460770491014092,308310325320554328553397198,20122408600271945661452939466939343,20446986576275353113437286687448017,355440572648317116497337315,8511604210797267969097036475497753285287011781697031942543207812807473861096747175564788645370860,8544987155379148112818286966620792445871098655919049811648642411588031602999197073378332916882431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 879120310882498286964865088822009734858356373007624486289992501415626977357427225582086159058149216305918111487761572943459909298146999147521920504072501426314692423191259325947307853789302857679327066394689758609684892526260719740723739936656572432490667267405343505544750862411235065446272536223031627550326710748682169850215151782966986983981233318776867642307044200669700984796881576874651434992006889342763739929076514364022945035047309584680271023905813133536057932085842148682464297191420677531683765498267589405474517227144965527002282158976238635959151521555850938678646355364289261360636275324070742707225273612388936205163042386089046264251041755450004226098058198050775095796879223525167958088566451730655408772963809599211262825570381171750849335334219627740330645870249954368935022560075263532562947837333082514150574998566505349958777742065278576995225044074763152915464081443250153081609569440387906910672639497013013897268305314260808329162821110794156861583942447543892397985066510098323533712868193615660625575927947756743039991701006147487648740534256562477322572930740278222574938244745706632534879363916044701366666487136667154164945146270897816666907293817974911446718637975652215425507774543230882558566974860221345947151041158110773408932656978357115084922300064603639143523977564259050846538226893798371264967431330182145421026939576275442530820213369633291254043380883492568307158742995225803302496388051370346955019273540223253845304529798109166204263196649064325808074092214274266057961702477402836108461506931682693532422144882113528007160589750162836955659777700937601586740005027293746209559266749449219425269366258817075760027053292051536944596699100529099615113433739625448002030217536053825591345291199060880983591371489219158779550772036101483209691037043362407743188426977948921982742936153618917140862954981552067276824121482725372071232036594111641438880224660871571308176553763880583855822875772760722893881063099604102479975450836172279151736678125980507861701278017988215439726141417865966760407872218299913519984324247650484080388917447509631743051088747307069771042453963311961223702612572881220440464574761905330524092925399614050535135244106442001121651847459499829928266179122661056233102226472526125505405394531361684973176026142578017090026264021215784467386559746330545708971688489410971951758777460634475213255016536046209327176403059523757837916873365263982043005736525148328589511371954076148681127439852235567491967575879034494704731895465095414968707072696997874610878257384900610968345582219779680716669467281408256196695183930808304321481399110775557593266443787010338049155827192807989155352305292802442478624584712041311870920620401549126286715256551756746892859605799440720520276900575850355593900755904277035989711788550087822039055553607373946240093541305511790307161409810607892836113506268332182646683374921715337905591722284652934257748846813842592497294700128280503897920988695129604909776042435138602756236688397137542093507660942025722278563211206812707824603909820821880821468962766942136377795874019582684974162725158182091243486049742061730790641962142579010149757192903870320)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1017791214227927064858658581561290757905919002899258398,6277865058700678884299559401590752468172959579768924019926,3451292827882233995794275639873566611730862383388778207443556911422750,51428270635708133853248338972653730843434997250947140541095332,28162522423398769568822823102903153278162082903278103909299092850712911285,11419370061205700303875422478571953593567288758,766340952447726502796385628609558739904870186608369093,1350399957476421571868502208374779504008652,3451292827882430152224505113844423691996376346230468649717222834314728,168167626293144642125332160143993216489,33650734734779392105962,315254382410337513847779961218970897219633557135600459170268686655872427533817377642427550156727921106975042581601791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 320857474492869600615334066788522190956691059286378215757722861850653015464290383596929115128978679577398492561638436244905595792595721363052471796349950147075432522800805200299616697415382973985609951650003403167094273288393608759016381462796246800500702269901334866624693156976258766327378865526636684504408216657725289540594668388540761553494057094551833583179571924166440261102658520552142567483582080211719790951548861848790263846138912336773232029832513500612887140698835016138268993067894201819942818663253592822815135391428287470686710445791791278544304663467049920418879577788637208867825614106243218779625826406458394854183226828113875407015877379519368070409314856043501022653802654597799847157154883507354616387342980661676041606546604857408312249373494554387439838141188874038309994272108304028996391202261963769984198097727328927885371078019713730585567328275046641883577121847960129734004476169727897782536216754839872990448050894625360678905517826840617445085298908473357028962191343233272181976215866175362688234232370535340509209255959552303955179577374771560609577614337756145400380773667838327260894515271379196687877573773592280702783143519410401397547573172356894804245245564452182407024016989270705590207802446110354279651262677297045996096909361807170660787777141550236778348702019159370927186906707812471696093895930030054745840903018566220275080400061383273091208814518593422659932511511308179030308935797541344678153353375112473390750626034509977887888484239522787973238383545699179711335215160277596472710093694823828185992753750337526325775952938063788408297892638297196728176363500371194694159343242403978764377144472969776416926274167929891549314652886379432336483176385494570132928458705345271222256630470130461874622955473398118821155883929679433996649667033335016010845325797297700168486850153185045472719892912177098576536712071125438089181380307027796185429317955364587190968065780169547582291145486290136371136234730394118222563081845670162472011381970747241507642969426769007604321098465365111408280815025593979326859292995870825099583994997657906355157331647479341630648919728228660075645844213126929071985323579287952092093673472535046383250259964124223852007133705041608080422027423515559965733828664906653272618978996777370620549390367455431298203372284293642639234431884210481680328396586745932811998925037115295944600166834003767399534292342487441650217407457103658530856092103394037924483531677254231724460341977181825054330402069696719423160472237581719491357874563130035606630672215934801828619231028391490604073637455075721450892085285230104388349165343237161887194071600143843639986950458148246938630072628777978589583791475102130241794387703067353180834963435708014748272441167533002506484178152277772724739738087218238837287302914888735156124111914861018541283188613862982261148016)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11240904201946077245576854656297719891614703211,766340949548422715368598559764496149837125986353553121,93547479192922694747143378877057610203649861885679,276871612317904150830620400,85080409535653122159773757138315386609,7871364076895762482364260517120495680310320064379090050807,2387034944959824495105736056571,93547479481510056414246764012086399504574495727531,1393966071032137547138757222116589906567119,11151712103540825691087999020226725076443996114,31140950614475461435347,10973240797101630572086985925557503430237102060,127330231016536296505162447615403528433632705414008153757073298607432210988755033053339647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1010978812049273465598760896953559870614757979710651826956467212118985039082186829456195774159701880615043534174663384427812462019018551002384526303427168751825115989505971678552308427149303479389509447394574526951912429865059110809137502946602846301427811911127211682023525514660140304894035860298657152340756705926783213973096857869895270611032652717390350626642513054354897201774465725459626538589352385509748228851737024417624093111469970791151287457727334466527466459046073410326870161618578741357082002703442566142125749882213552123143208699963077373550847609691975466911245594680893016118148114158457724936138703592797878162004794201655912203322160643414065879417746144774144874641561518838360800944653243954270324052406402502869970710256701499738031008266160483472321233968635890432154043467238727175467664461055706830520707786310031394811723567469893770070911579169387919419969102895406114584498647961497256279584391662568387465721668537355622058861696352769205307970950781054305477510303707175369526979988468189259307517472158979452264778721837069263547038318954674009233124250969963684191152195864290423671792846647252625058319038559764831093847043817200104190484377858413588006875909469004824844909155280247340917441001477606754697403958269437991150177727236287926955277955459106484686431860124404907866532299975392158413466515828930413199665704518991321695516597103264969506638801407447624251886433490210998023772537884664101628317518368991131210658117691969280515119530474449279930293953216968620581643518086665445530178663607865303404600751598998368233120903136810103483497982234903513322845073617302885797799563656424415093725866943579835241625327994593362718814833459916560734535527823632941103773902511536230684318531105659569532580044209286474291451107347533538878231887689809892055723813237554676201847696747241206061691228146822080470927443759685251791288669502783707101355229834121161899558599326984770148278721537935634684486373969592664436199769659184077274303680197056321882325965938855201043997829578151809206065370019835131480643243982545261550693388995743973548516652223081976470344188104868030736523350923315405286450053787962767711525274565385670594878410046859718284110459840599337253612949573611503129029481679321996291127374935110259412315649076878968270551018182298966855440045429094114742001728230021427452073331872161892641215764308507796627463039475405841667710592351891733123989832381344810925432218434815867477635744963466986291730314429714702150903699267816279779695483283773877725400406674090128173256476915007510964587321717987644972197880292733217238545954699418552473224913820640274920290266900153910088803369740910127647050451215112656327085713318065781427718064308652343489051715230640337282839936484691610317079743032481651515066161976739027132284595795789023800780994729372346512420680997688229022716645682086453860272100200098835341386255076820496)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419370053895270558379731935069133937656602639,309522645521136743473455121,2270515502262327715239166976312189195296788,270825063190952745406734357,20447125229186971148844974011097110,10385792165138046678268707366707224,5709671412661099844443993055450156801723605019,696981373615856914604979621026630468968476,19960278077684647973476274214412317,1246924871428073599037191402203115724611615,217629670238307296582967328,1350399957476599840070746818299734034096165,279289906697023172663287867,3723878399419406447471489753148,301050276248127125394169917,309522645665370679878852670,37783526022810445783104,170161711735166838512799811756113141826,6081678710073506439036131109640844150287663579880095621187,20771653636793704553844967616684100,37783417923224175550534,691536856232048340511687632346929394360391,766335836433808616182557345210467535183934344572706892,287759176754980183470481502,168162757960178548414627935270093070439,305892915628477941418532970,3451182565818722687919561474977880519328804975782065571346641125777525,10304702164988673973479291074093174,13738614884112323591213040940630983244822225018,11419337388782212581284063215409148429717086332,34156647478486546852604745595625597,37488324114002411823233,2505877188731220968504529133699,1290435816098342059618148597386228392042628,37634745028553745440904,25962682755250377431154673724072073,309522350517454505678577803,290177175950145438522712204,290170534095339431124181133,33650104151658129170574,275659882268902548737269903,34535439787401395216528,275661653156333624854225041,290170534095326230542196882,475130869257704381985464472,489637979093079932081938585,494473682371538448780763290,479966572536162898684289179,2227012522899344655527664067824031256846493,1219675692970569363912616269401430289981600,304684728561435151879807137,35422018535405177446562,1361294976367178526699416910607175887790249,34977837320018503049387,165507384894864844945265943636241457324,11240904201946077245576854656297662713785917613,12657055529492652490049468441436334,10973240797101630572086985925539460442811179183,1355848463355920025909220346241205811978416,167502525477800362327216087286110658737,36602159508052907958451,275668146175924032565715125,1125538955407991090538327186141788566788726138115760318,168830536261553556796081254883458490560,89161413392120901211078146585169263922842333749443,2466273990020272877568820814028,295009336624980509334479055,12657233855728945638843095019823312,473921944663196409300656337,479966573761269555174187218,470295167204352521776537811,493264757849096867300647124,478757648013721317204173013,489637980390252979776528598,470295167276418912981229783,475130870554877429680054488,6958409684646342077250412774977488464795738330,12657273474646496345280767196274907,849425214404512010860423455293739280507101,103689601367738284494538955503528747231,14317927842670658970193860416030411426120900833,12657273489155673152846862868160738,16949415780087228147821484430171712721669726439,3882368573485152388556256059624,263864414585347761010185261654877544681,103689601397445212166333037499316838635,1677015193787782211300204988976565635031277,6958529480656876188254014791115499169859018991,9219960152857923187147639239332647414405950425437859356913,13782709960566327266280276266940394693213430004,57004273538212893799881506151097591940427826471158,117292464925285614764157817613294519605855714681080,137394892017577037419120390042457896737342462140666,34535439787402737393915,766340949726834124133332590179980154881290680421720347,10749961098618780020334642410341100172902015261,757356370061733656746648461809641324837944386953027899,28272087579186976259437047968483431309255894204979569091795720143448711484,6277844119766943879132013290546989719125049290012194906431,30830530399284500837718460707807552,88065688615649251896515383645048860237034720993601,20447125229176935561578540681797979,754365770507542629582567018131223963014398197149606263,28272977259073300845425783334065080007680053345779633973266486704990986659,51428197180681148152824928045918194296540933754284984475984335,231612009659284922664287705762638744438746991459958161904281597435450533749224,70000434652500032196853793313927230637158514709702798095834390495698632943996086437635668878144971263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 852811569793598248790440947112789676442357494182416843960933335644896144009133561555412822378883526732355630834307126741840227907561173906977829817483748788858337200842789536053195290759420581845012480623865043186238440785703297002409210173550652861626643579973544661417601443247337480504787236541914013162953381490528613177128185822677086092572885403171955728156524289028523913981546880858710162729281345917632753132108573245303540670111064543100144871338094632102668523024490642875258957543103214060058670909482608697793688622306122731168619512004278477603720380019276348973736699499548160799062579789524508448668179586213039901082797661777496520439382236823851014258578491641605026765131510050859159899401192058483601734098077854467906300629053173518505253485331247234742770553241783216625164214863776333623371270912510725094169638519272266005330805855466447320628910082284980358372518082039712508363319907749710219968388357900361631646074798655534385691673553669723863966116413614959800172007299353682412657666166069732316944537651954999508017733353917221133175138730484625164483735265698848462789664243733469156516938611579228356415101241882398933681396996180339205965018225464060793067294164240041849185873581969967892406659814763738150931793832412570638745096793984177972211261910479671690315422142046963471060193748684363149928754188395752739140714843548456206456369282733839664965322523679243943095385749897891674679463062918760269221684412728981354037327332436514615884727170132200991592675179244349914132883779356661588098437039113509079883426037252896136914262540162076326044156047939028149618053968845032326772906856719389757106689506895578362440054037311015220236165205367495183131934398461378685338531044904277163578191727215984829297878567372370627511044745875473102331201645903628204780260017656093993612708206066168039887925828903969724120220061166567173390870802189657536416993318902257172529359706434083396923022066869128625867828411295017519229025308681882623939893173911086342461038641188879889031600012556030522173147568450299613464713983058002685604618312672349407794204112621122126092388754153996691808764823174757614881405427891760781568448341715350386058419350497504937777960478600408052894650937692247268743081086598645327056502348294596993839310442635690514840882625548796064951128645814021169937616220049411805209829657045327007929611878399938855489875924245253669882459397846319040402742458482231517650105035583256966422338085775090936703429965252308940019197658698674952559446778031012056264949722914142810365776066544159604784497876472305595166619486660615686079620155535242547814771282046896091878823745506341021010633392176917389758881526202114333666157876406733992310986175862320490660869446332402982922388101807576961391784661116817323328482316535068957044127660982735830823620803483862733784468484562313138534787149328938206013187516731230694258941769747843810782293548376632216424793100122903782436226864859070522808699755590750193000071871942086695675058564256565099135894685129197290270141954527204035352673683697284324808886620807509396897186727346055825341912346350250402716601213564617337396133421761432813323363157405199961908011422027197218439837805890455623360196458043809171372435100940750811560065279996029743499975851029416367231232175209980387875917155437)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544669299027679888627526033742142676033313055501,103688059845187285230020964823627211534,12657273481902561029092044146877199,162184314865784846490311425783475118868,75109576449606548619027552336482542365,849429202818636400780478022335873601905438,25962603507745049944881226211926817,441280947605667812788282146,9219960152857923187147639239332647414405662170871378092835,85080409535653122159773765935213781877,421299791108079312025311669025819700175717618729095410104069399449,33102437573460368920588913474413466,6958491356401762392991561930774108878141531035,1897365581141334378243498993981997989243679725414919501911956912085729304529216459,170161387038323221750205428349486900176,301057655846588688633406418,1393961414433865477415498402029010984772564,3050356800613450082207563686870,2505880815361123995161929884634,309522350373323924439933915,10385554461308428641178211251430367,14317927847324904254923858316646093473595565024,309522350427393520863945697,170161387127454904431178848954672358375,270822703088575216857523185,170161387127408960675096847577988867068,160190148521906402795225599551141192703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1221313957924690897437607895218067638104087411765133690255028723201813631808904822732704278602971960601491274381195347418688220130540909904731559641332182996826634581037927398599338621466552209915257498874548574000231485487423525833663897020478406694138900171797931580089431001070905267822657497415561956753085849750136601824810587676597313951367371056363982057002909518810885653725780149263306451807968350278577511087972115847307125004169513754734245912813726222189626735420224539031922282717035678133225428769578100683457753252431861426225081275625158555379250869588630124893378161386795680329696115855175574643946814503730881944693702776150320201472953900166306451665815248976186542797441502329508334366630775002054139647102514962010222825729145405056760664410955513480444585312738735456312869997642845809681054534800850570536416952819777391635306848395650009207470678238487612114744635217650408427893365435846602412518373554738366634730111813374922957902223634965169221751258214830848178663088256733119398376789665582078323850538743195525141268148849634182843342670779131387337552494960049743788671714941446123713898541286181369735245360085996703331253566611813876665756785578073890696241697835561645805234673875589180976599403167592187550292771788754030711547238441218387769311132879303285736504832917795220066901258082917158121584905733455347036868811831938247114137056182622635108239319362070232966532600550361731272451146418486099128128903090562165668449527504636147525934521197366176075830296271553045548325915900290356464180052407852771849998726649582851099174792388463789734506237165462891381072549372159736298891701172679858917292792763910954040432719140609301679327876402884502202705485660126239287709357545163482956329660441694526567928679468183035591227957274048441782600310867083857468335829463901605901186963468789638024935393258482453630822018226403606420137397198515044205574274141998318840327478398551739190676005568767605905964425814882682783858554000057500607320310877051617540646501729388136122525723004919454174344818003664237696015760903627045212334148596394014807179243731176171345998084713443838147541174774925464717841786983532298526239001204503227220889232551551428667103008415176290477193782401125569609358323252514336101320461590632498827847696990026424781960185821915058793328915294879452767648429431101114448546999771641435644584620754253596008809610493042495927785732004151253382878464108675185552931005063691805204108265832709323622130336494524142753336500905849002621559266788254862169260797740608290782116614796748664726023756879672969173351489301449118315298901208528685431457126704377351846019326841772813076260044077334894412560671873372102557624812807408176923444539941037584303229324391007850646500040183585830207778304084987405903232472524436095592539874749266032542981545501043846952607461436328025473813383553089821983852773418482817439695217667507428505716540)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19797889998264751588655474400470016,2436561008569273250905637692418,309521760167592153471820805,2495965203722267075880380408845,2278080503253122459715570115598,305885979634685230510646287,2466261898843615248641539580944,2387027691404276312178948973585,301058836402119036642305043,170161387127412587452267461089361273876,1238086333625758402057611093013,3723878399419406489252126827542,10385792173607021534202577307345943,20203538195173783657722684865160216,24421288964529243737228144368985113,1393962083591578683029113396458786908939291,421298987786077979595891038038898533776936619765237185647169381404,16771837404489384450576219487550654135522862109,85080734004695224972493117330371519518,165507384894864844945265943631678055455,10973240797101630611707111811769702385456686112,301058836456188620181382184,696982703006230871793214337769265763066921,3050356800170584100454366061611,466978643360101002203901590512716262693695183320392775,137388112438588189887150912995674580003311439455305,20528066697087207211840612428817497,33832178438796863478068328027956314,14317927834031001179414994650882482255185093736,3783299521305122719464814519402,18600585601120942587113599606697196462533649523,157530394208515795597996632554759169141,36602375933722696131707,33945864616753132086398,276870726549887653323351171,36750364191107796837509,36454369571815103014024,272040927094223846230598807,20771683313496754433417803426374809,305893801954967168909976734,1897307680347748020365789568678422107905805322024485301204843359669486211691586733,309521760077504773130823075,93547122402778254678649409781399853642516683171236,34536232493501968688549,18599670923446994317725580623547703525039187367,20771693319792293485995134670480811,2080055731869835063316160683557780145874350,20771713123198322489190257431291317,20771713132877550483617742307861943,10304662526724178028491842681873849,301058098604442262080202172,2278051484457920588011283555773,305893211515041622128469438,31338406268174693961219333102015098126833670512461122297013697,84416120086082913803342902408424957379,421286934304043296865180849559358228880962418565979573648616203716,86239034614556544972368269259655918705180991694278,170161387157184810844229622544076776905,309522645683385090199987659,2505873561363520493799443670477,137388112438585530051886150960845076576627042461134,2971186667128732985179490133456,282921554762881437937837521,2505873561068372577624974566866,301056475002731200464692694,392923914821082645800035801,137388112438588189887240055558836026356512779544029,36749301304219056874974,20203726411631174452468216467695073,301056917940763950630970851,1792736673555257954053372388837,170161387176995478250344712982487770598,170161711725256067742652086165076583912,138255939232536870584416698647663912426,32174923050122514114030,9168649468946111891971136759834095,1372178029283503742182183670969576860198386,291386101679666072031995380,303472555520285027469239798,301056475146855184633570807,170161873994417072833907209797783922169,19148892559436278196838612664722940,278086146560290297763210749,257525109368818199826408959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 500017323634127790145585084458778169405379712590135161563126378813457756146300615101236840292108346041858863039724230801066949543660361784039691148405072454632800175881260319072145580361246016362449138107725324100999607331851610565352666286146683212519513872689201490408941868463987398835592881741098638238694883887402470052525489385379971307935909335784783504799206319368589135013426841222249094254428052776269586194986975344014957268015423237362747011642621096323987528551180035964556709489996017612770405347561762464973598716273044283613487265095937234754526037173859966700773923718452183848859917700844858935635629466645022934058644709645890139294274577199400467843247017707764103856593795090177460362816497609713215629056527868039681141178225776468601711480668719889083237207342282418362017686148301745522552511749766761812780254094625222265041899191758033496408008425280684331071321266619594581611382996516807084093184522831083223517578328128770665993694310427629200737986576542303219814870351338286534312778756519923567708394552112554543472982958895628192654005623266988501606760013797411500328364777873278837748585414736965954497548879360421029901135172379131862544839171153363814886347690000517851136605808961531739133152237267278843882160935251283074628817999777298768941091850028023779737480106804335343797080438325757741083538561214930530512704539932621138775049998742523136689819116953416734010843231603059587170418456146538839822531289990011188095531769402032258488797471296178410220580548414622911796720706209767955965365623380775095208157028790342759904077217712112113036477232512097606519968018056663008522844059451624055966837257364470104769190352584104329360212464764699777757193750907973015124926594353465126900976557741840052087266363891191008151286791483492140994832652323701990693808980245536338728468285370386748590768224108478231754211872143169149238021650620123678704651598334877928851900683494817188496585036447515404231539007744293846283566460077734357215179871352021730660545853356108847702688478608939451599044827800850749069080698711392303974874781735005588332592518250882062156770053732737188696137217534857159954761374109350458282858113854445443909162499455732271368828852629264785943357273023187870994420556477073805045958354132745178747959896887920642516521857186458977352296790031548424571661876537013167899963639194046415599569467083205662393102241272100965209783265363137103570134806841485214458472379065803331134084629589680606588639337102245524119099304017324594382709402899492917108875032587635073525550457768130480169933792565301531766351998473346495109141335329588660381613649702899117015498448114141930600470389074738428134474662548657203400606432884206790500847335183391482865124390418057525672616445444142551920701157492850600926629370767008567947103459378015979248645878825475664618849744312885808584663665512785612100241552142774469713818272832555148490296853352142982248927293767452544496402808966551988835560083937528436866009789555957298346145516417848119249993828849170792736582035041498829018754214241915407881149982717849001829107799639359373322923785202681090852324050062078375945651067615311108026705273188111757790475548294360769692750262996050)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2367227903445868810932587472384,3050424504739119251528302044681,14317927847324904136081614545249567292070340110,10225277226569730776463040506832914566524211840637977110032,2103086490134293809280398559441948000337998920603481311439793463010842,696978713618045688164392671673345446290972,153830005858558188855064876235695138829501859538474,1125538955407991090538326908843219766863535764618749484,960859872667939765450548531804445875434662276384040506,170161874024082901602843123854678566460,152214456147500003997309198988722710089,152877447324839575794104309282253973067,162184477570773288781391427703577388621,17485831478057574372149987683366254107119363663,170161386592614026819600209407701296730,33751197367694818747144025395963483,506862814016546059298854201504238757653618093347027777642088408677,205376111180572908448973145806877763177,421286934304043296865180849558028026774904880932286211945164318316,6958529483313628457412304093401129386758678127,2270467642266004426048732113897487548065401,2268133457181772439619415975549,16876945707096785960011804034147999,170161711576683920953522610655330182817,766338759660052607719649245198100609980901121967663001,3763492480381408793662777599899,257527913382010391804913564,10304702155311216668300309454006175,170161711735163219262189078864110430112,10385851615280202795499763614623650,20771653638002630373481587023947687,421299791328647921334829071549828413438549181815992902197799954390,1393964075810533938533087295309728734652375,1043087760457010606401351901546281803586963205512993871471674253709411358949305578864201476088,39315798479209617039326437284146800946145268781074926742499248692775495679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7863624948833522752735967060063218126801591118491437840302880666474323709461853690712791892267599958102878409473175248904574595249617335219323994180527237380837973264717655060646268401033598656877300716122230812484362100546835446702827579689937709220638190504722196478954205140539727223631543002741755239283632615535797793669662613405935944279444950965812498615800602525101352526421043169960070161232964968548578323335956910831575574380415452583786424283763039376681363249003498333151786075361372927266025451717213578455000743488629536386204558673481256185508237157363742153999375122836536233463436700098286851989567479593370197467521285896410557959315795136072168987884383108567133057341700014390492187942913280811778689046944816708436767841248294288280449418128750144950679357360614336432038453056129317396593731533216457123453292223261869238558418832898663062288580745045107219720101233632665832753994556192472818515999945498624764763965052631934992977954021731765799889697039433377097542825737107752885237233191061980723767984175808206304127600916483524298248377945491252453326614419376280350714846168323351878677599157595841321565031793980451228964445664318624535343204547593502091634219968318544223406905019751380140134389621647249837142153833164787175444330911118118229928481595181588515664358582500282892186212712535466979804488864588266597277613727133254833826748439183663054607764059652451429899012568480963687068848058830481568301075542873146417536233764200136549061566293644613487990358843881574491255152804790288293765093479716141523554892351700545737627809929154030207959596327252120953792012754744871133796361391765967997804272294702989862869258618610025444443044779022242273695640919597494733853741739948692940515373170891522467548401422982119510245537497145650619057662679548847952479690830108321905408157268848083395747066238499652155025344289178841658836462306365167867600529426973159973923429233050845397479654084839409068681061048088305269477408415893196268633126378453410558553480545229155849058868083093552979059259242939475283092828731293946460401882722007746894524552511897065617534377781490111312269713131457855694440424943742499861861805249270776984329006961185562275148179860386524803618913688527342781390976831083087984413019291889669981655831089932026286104239230315990801134096969269433581164667430931971589105236493160695619622403088452907403898413128260721313636251974049022725408809485273210365039041098641153740002357433775783941957199539959892073009313897208669930838863962439269273345149967517646864253128155141812816149803266143273820969053537329211644801521869309722185778630743237462299953263038599394164625613130326054531567172039813200967936458708128635391546853177002877115247627327803254999669986966229272175111507329058430133271721299535165701992185433768397966055018578274368283470311022014067770639417624730617035429660496698078485373362318319657100044524595452178108438191422842917338994816412591339877076492991848245886058637727558)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421299790813741392590857375873503845198293749342453677277924173891,3451287890565289103617332669531153948863034817973004530863908116637771,421298987786077979595891038038898533707608337358207063937921198245,14317927845331143470183183605634862644076619968,153836785437549695249020813357709034418338196760770,153841647000002974924865668144292471761146500491459,57004273527315878147068067419644362347183227152663,1355837829613103192037472309495327957592345,2134500912848824996602405788250981037549851,252695751770303437095184668,2367224277700580852878193600798,281713662087026933195385119,19311191453972049745166629358938401,301056917940636395470989603,308311358410126099634596132,305893211622991661932357925,308311358338068505596668198,766338758946249089618397888305273863458441940343597352,272039155179947862596135209,214005698324057613212199210,20771693327044076849648708195592491,1372183344897729691091612772431845548501292,170161873380352871805903853521805912365,1372183340354044007495010602451867016145198,36602447773617727252783,1393966072005287129930490636430368662497584,20771653708127116366963800686864689,11419370045916900747433605476689468081352616243,1350389320082691781172068137606240854223156,20771713057915590144005162836830517,421299790740181606629294710675625527688081277407257005991222192438,20771693301650584087670920284350775,170161873380352871658059684954218834233,305893211316746887271164218,170161711725219796573844655147236337979,20771544752475155859917460808280389,20771653708120032312829740883781961,170161711735163216900429240325731395917,1267796896192209237516976695632,1897307680347748020365789568672443104707446483237380934995081205444361650357152103,1350403942564537833399225727999505953958295,6277865071854416654956248658354870459573479391245598861816,93544669299027679888409644946620993030922366233081,6277865082087470423003937998512995259303201774982052850173,766340952447862639668690030558044622558216552534911487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 42736153025304067073083024713131269572301939758707785220478925519773839763111464352557840728498193877200789249078686036830282133007666397509301723665437530369488667533383681712533492683091441671963987291747753253524736989403077845689114500294857231362908820672260636607292417658739612152741222217377959279576791669427706369743134206459931828327143679674300444630158661251054073672837209544371622832235248208493640272422283297425799106666121119300509538160065487696818722546693972752665898472311880444392549095303227121242951058493895685053703899157943147166605513220292364894173563425717654830519046248572181975547907187605412788238410711018115316294138482752544374121532428433334430611257472262696043142621495170890271898534155660549570738293080777278968940366570228455095610215669503915916303304389511792189123010279958305415573778783218335000218115782375089989962379723770706260849325244612877578218713982056496681906027515023578747849047009567820701291560833303811592718515851933867479278784567559103176809930780328623896954763132783704081858678209674202890732079378350059806366497340126007145859506299369497584928769984166159783009980048619010307583203296916371456660052094116508645157878901929467154292109973919689122117257015660286257479966885059574153861804320940954046642519827915031201452155655192855615509718900304025281575423538132844497936797330846978806876539131342861310200628767975695471837533382020760687752378280737939397575984670003588022146591477938169185405890813530592511815292615553735144079871929982778187859222073799279896092976243542017322435676011577934424423427817941937722226349856319597111982383022319708834733663550722165145350901285689245135035506802721831166545208494548582143255841406052361509044250095093848235312164548055574593849567012099278690574215126583800591083983649237180498994319166611897889447537685892468745317273231418876503703910982229664597468779827338356728807844108029398044761700272098060766171071888664098306256607105230568457688359817694795048111374496424544342372599715303176347563072929008289892588578999601453259379354259293343958942955805133818261619083159468598307975387108193585304783054642944854797354310399961539025029845221836544964403140174395802525541905728810331602311903724636887345693240872038869515456102553323643272231599270866876226987303145058868088047221860242060019036971400396495615794269828811789996361236030815168919288157744086551688876991122118902573105185367875790781904999798453889633369461331673289973747267568677548533009175338759648464088194501008984807725906159409368853840272837872681168883754799672756932037106275680617176107559134200395894454687215668915483841395773321437345229433801673086328632231367929496996244212261970718069177913608648174270913048186587239866470054283826392705695758434801097423264063975218450104572003608337444449076660087849805051151996012427270699850538453930202059729235227905915353742691039498136095990691435672327853560647138795962462925252565536296260413807748595877250364225052966132401172)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [158197280390935404734946256411129948689,3825489046408490016249500160089527118792211530800216025630,301050128710196735666792998,36750094003724708784679,1355837161834989979078325829782058373622359,84416120086082913803270827221932485208,93547211605759048801142002520640975757804550630052,11419359170177657976449492925188281895840787123,143573905762316967566096679357058525876,93547479525041608337676404373319150223879918463703,10385792179645156513637660393417436,46773449806560135522693736198310859043419420240650,766340952046133403516938873210880379817561751146081216,11419370021325858296950643397544576072995974119,3723878399419406489255348448232,51426725805370768604174641148102479956093694675053479245786090,18662085013552287126966349375351787,309522350517454505678580716,20771653708127116943552108150270958,11419027014041464830124499281970633466291563503,93544669299027679888379824373133284958302192413680,64283799614467685774047559716828536142870026639303257485093887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 123893747652564644477261438024517418733835938148330492880141022122936761517207649207686542553263901244243434544873614018225472838115221705795147894502021178173630320820414749848487146339366635901902695877253702771213989621655467795435828876495047059666481927944120212351095969884376623417516700502783596029957090697893560837457135875011272113098864458501145381639632596737740855810040681000955119350002836765769308248904727391833516705774780567864529393715194000848240849000482871304015286335080564894269441426673097445563333386210355024082030619485609430608055241735538038490002679450400055359455502052692073878233642911219487041722403787122688303337816101625860878074813045615540892549035369112268335195967417641880179475485723657915569576098248968447791858236382570495705354289578932701639276714696013555176602900002023937294183089543365707976612955014422249915877244715038175226082434362186785460725660313886169885948816764073582014930835240265819534949840489040509228827857514882180571125448680640773208430573068796317432294370915319896740581792604896298228038995988418540436320843469085423062398087376321226661114741385348919130498329858735896450204447521019870751615551224576949235086398215546583486701537877535139590928091915353279036225493730445810295872360695884078481825920625410444988703749642630165658995555360731572548212654178387606972431161023997557739091116110998417194622891450336674882066045062838660162564368988284960315136369890882948694295098286951893829786822730952844622366087779618005415273749284930018556253820276328383346006350199865839165535236416755735471963812902933062477727281106152621701954436939512352321536920275447760894945969863524919781629314617229508609636401633221996835497166986853211749620454051956074321566942657204806202581448280231012966398915844268606515301701479113495424698773850440785561966301865771011094898352501843255849691770101519248670326997449914686487031147199546656726739750413843319568274182253237596138236754512743916695939767381577365045514556774154057418551732236160257393995223830623846919424582486853162563171999525509305723005687707149183011639283616983403685391590330951795205338623765401807127534577607694571227193791417761644035921170988039116381855284988818703914024659956030843164030126150568301104809478330885205671554448416256908089833005393301014064403037735474108579847849594808770590676045373182615424054733785357287550478462294920135580607930720006353583788924923344946608236303746613753921381790212914666404749955399486877387656798893074754308550961715490954510237055176462922397924594565231417175509296258330125588032838487795666669480299771819245358703718998475330570708223375013425258355578371131228300027032554832437310109763478772562971609648792977491558830713976312874442565034882958589988596094261379923900510305830539383551012800565314667465554063523571910635685391447143295583789719946285293566907347739165072648064591092381890888633748288062224)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766338392098968795053225486068548214047985851215785026,6958524038793161484832310774143206011983146056,6277844108074752369076023181556628274794944669640375020752,167501389395373200735996580261249559763,7871663436279304145323523556930017828915794686304223898933,6277844108074752369076023182032003295542790560462100376916,849408593537194639305388012434523578051927,3990493405724756685455964493993992400499620093366975992607565590736224,75733233179812991487284039624758844272133611044706950025457035,2193796950078910610123612972779697380989656613319001200910490849484089129863785884,279546568908985807547047369975638868932323801334106439858893327733999498833322,32690121979697206767255261134798785744893131193777512036966024416619310509,3090599445099716818975295373473777003937626313017937939525132241262548541818187192,463021675657371013592871821286203191612736270819355231613781965692547503410045451319434741207339934369828223276166655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 632775534340314865208344594545229718629985435580735648394759917926211212445955259652415160773564331274672264813106378922514118225109750612811602586668969020909249041079939892788049441284642584480472451259128736418467365874580655384762686921068567256281336714896827022460280410877381948138695803175032915562650387135467308514149371422904783112267534714159073694200386123959155151206090459553044365508303927151703401041232233441802707786725564327940966879068410819155555222079393385582522031565617057222280044778220334217723660483325463915085938507338345132049870298641999494848166944400131658834438297722680257303084005030968366706316884063089276234941354361971501536336043744426576334162765324032029710145955252757343135001164506353325785358468700668305741269027632100857723767658135251417907308498582156713504550426822610504043759676718718628183496178596221419118895587293755299831793512812680727832624277149291183381260205152053607163594710236973472990135449507096304558021888665526555290821122676845658992997320199569827918567453453811126775275767864210278028688738019151429211898766658312814872747863611910205191662002619211254295716863763997067514401849641372438488226644357405927256053351321539771099371744697237938274878128795562218291343614201302443499871256586365363608687404812310587755554837254653142343864837697021094185726660506716075667195363229210757925901803207026305544998562066120256898665666864081925589274575620896836629169311773264672637349158136403190954543835307086129780423928057246625542024628152308085749134523445035690155162637663977090605841740313053395711265451206448120114580664302300283189008455827563761576970877409890685738997826601470625829926067233257462786816283000486337177580855390059868603299037263161659972144610263407381425601237159755394114066568785555514206390411622933528380841621554428710683670250842590312571041303368144895814741383742333357577802247550022101164221878012543615535606341650739569081913283128512279522497724468250083071899135898047425175201157388505014700887896160275002998316843310201549931752519821885776982591373046467016385329056055366298243754660365466225405979707252487764257521895171987004783153103596236376568794788001989636905858017424920067806369544882654768915291237972017952199347023863810922136320508123621253832848096087121695765132832623094070083313241553677964382841844888051072715874021906212023406840570855318326097270005718896513524707950194682546821949098441951678049331936662990949797990938570264489393645313424456671358908890945015197430840023788278147948638331422257072416674740966174005457531397260076596086863169678311414142341166616632893323004535417440516765770925291249808875687904313099787228009265782694656813286993408478216500747335878470361934006346576303226409749965821477487213199397993710693498130039347045603088956470802960371210)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419027014041464830124490279743352713916592086,305890849016480795949150170,93544669299027679888379890864348637777674497830876,93544669299027679888379899326829573238462325075934,93544669299027679888379824370476881736500987604959,526612885068591304258194215039564936277828092401675189813118808032,345608540674826960786882245703018252469935167649758652597382878812837340032993,11419027014041464830124490279923496699011411938,170161711487507503589518466914852941797,249914985616164456494695422983499198439,231605383173952464286009430280664409066640701481095856992502842275698263863273,51428221532991640678579450578214083218414323418611807220019193,11419027014041464830153517928859962256776900602,3410742645817996794080268396208180155816903025878670743993528519372799]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 623175617967177281726219168436858238890119034418107695578403345965856629894506330749853200743961379567932267605277050104154214082687156148621592034960673135805060651525440871100760626232000224650781592861049130605834533574992146071774077213145567220098880487076610627730947373230139282660434751289648580848480963434157041142828969630331519042291585213940125958798998541316563904034297954238638738765654731252447657119260300915746350794224938639284568236292597876963452576040944908914750726425831318285959420846629931426512325392621900614982524344276160355871376637161114090359060627995027655823447697689740088245891952367728951727717565042638625215808333867180786889900463812711639020674974139430137818136874638017133146200765188549625308569166539233124775075942963972216402049856870219089874276512270767570583690144535265967438088692131443269437861591797945081285114548078146564406927184429524085166722040181552793195256533976184555931385818670204982863813455928835750945999530381099985371895060649525681080023603962457100709263427941572446563358988176326266412619575067160587028664797516967739352262509722459234685462198193251817046620097499059342750532188677584513820806412476354303837332371984402765003295670201173456519927340491647489931386286952244167866297188596748821134597303646719408529359144027565586474803874967458765628870774959298551480954561215693539798772705416535784194184240338856747918063792108953379173876722808335990600468073147676101510360763750918786600455972997764482481317387773231769339875302451720620211949278669199284815544959508554959200398560798639360133269496241097680702567523291602877852867116081983604357293169806741785071432170843789632395159444099187074192044387569270014143618250639608395593091490075319998378915319171143634809688405689200062796515159994018275591457117279234625130657152356225848770927511818608340685749085477159928609385767330036271660624129030512937904483861491676896977991796383822274773068958227465760294188475397470058518456321060522834775403446092347061908136374173450080290018730308725341150188479511953028692152157588818472153537491682311179019385827754752748196511931932100470858519766019197736086779527276030927763958577750924315603266281989112111497623589252903704843678875746469911526740657305276147271578266369987704341247796498542000334114468381414909698350224773097881157242643579064853637988215129957946954044019478509393039325710561908793976651231288213165371319449916807127693312093711440631818889751535883372005748412916080655789123961041615965953039388041147088690854443614556586611930833885052307653605193827090908234406511799207017385074399585231861750830114814070083462674409964754303542960587600894547104335539430659044943085018300614024194735727725795220493711059350016074963447892011333736231782631120855062078990463843140708067188265825793553435067432)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393924196049983499771055942333890225385585]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 114 s16 12288 (Replay.Compact.unpack 114 12288 13445313842375320635885924339929519242247586666445758263934488133996415194312102733608737722248373276700624913032124957911034092802693006484801691197783710563750094937215501945534206334114578436118504109841006872566599179926811897222177281824906954279643058482838156761346864836505368423790129366522618323589159540602323671280297536181147390443215741242001316882272653920428866343432987682515861602531395659012970117163695338557191581742512689146710084230945481321673125231891641509718659244804284187878097474915251749427938346269388586371899644721756691555430747006712736596328291669889194531624007289936558639278479739467745777)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957620146402532714872832 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12401
  rw [show get s17 12401 = 115792089237316195430448824996185360901915427555878881957620146402532714872832 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957620146402532714872832 : Nat).testBit i → i=28 ∨ i=41 ∨ i=45 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957620146402532714872832 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957620146402532714872832 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957620146402532714872832 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=45 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
