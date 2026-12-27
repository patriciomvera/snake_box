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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 7527046286980775231620)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600842271574514024582)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 101715631349911))) (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 119309428007061) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 102815008776339))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52231030431767) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140077751713934) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 53328528777241) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113556504708) (leaf 1368103))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128104447402149) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 1400875) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 97318524510375) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 31339638579221)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 31339638497305) (leaf 66524279119913))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 1564735) (leaf 69823216607263))) (.fork (.fork (leaf 96111964126363120197550110) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092909203) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343)))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)))) (.fork (.fork (.fork (leaf 1794139) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 1843297))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 130307766132933))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132901) (.fork (leaf 134706081079461) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029808136231))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 57731273498665) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 9150666052579048063144)))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913489) (leaf 70926084202545)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621024313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3490067))) (.fork (.fork (leaf 3211543) (leaf 3408153)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3211559) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3408169))))) (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3195205))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227973) (.fork (leaf 3293509) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3539285) (.fork (leaf 3178841) (leaf 3211609))) (.fork (.fork (leaf 3359067) (leaf 3391835)) (.fork (leaf 3318163) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457383))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441003) (.fork (leaf 3539307) (leaf 3178861))) (.fork (.fork (leaf 3195245) (leaf 3309933)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 16912539772)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 95668115193886) (leaf 105563719991326))) (.fork (.fork (leaf 136350046027806) (leaf 105564793733166)) (.fork (leaf 116559910174766) (leaf 139649654702126))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105565196386356) (.fork (leaf 116560312827956) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 4 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 52 2 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,81369497767947,151738241945612,151742536912909,310099059052558,362875617185807,433244361363472,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,393666775060509,464035519238174,85771840229407,94568470122528,367281180872737,376077273894946,499222576205859,376077810765860,499223113076773,393671070552102,499224186818599,27651248168,57720213546,62015180843,53959954476,62015639597,57718050862,62013018159,195732667797553,230917039886386,195734815412275,178140479787060,230921334984757,459649822396470,477242008440887,442056560644153,512430675628090,477242006474811,512426378563644,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,178141555494982,204529834561607,169343313154120,239718501879881,459650896138314,486040249208907,521224621297740,486039175204941,521223547293774,521227842523215,486039173369936,521223545458769,25503961171,29798928469,32174977212080062009430,208931102888023,261707661021272,477245766996057,490440443531354,543217001664603,477245765029980,490439906529373,472846644777054,543218612277343,490439904563296,490441517404257,486042933760098,486042931925091,490440980271204,490440978436197,481642737930342,34536448719079703908455,244119231500392,525629111111786,543221297156203,512434432610412,525628574109805,508035312357486,543222907768943,525628572143728,543220758188145,525630184984690,521231601340531,521231599505524,525629647851637,525629646016630,516831405510775,552017925083256,31947657337,33021399162,31410196603,31409672316,31408623741,33021464702,31947067519,31946543232,31945494657,33020809346,33020285059,33019236484,26577834117,26576785542,22281818247,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,60940718229,56645750934,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,556419732115618,547622564827299,547622564303012,547622563254437,556418657849510,556418657325223,556418656276648,538822176313513,538822175264938,538817880297643,279308438048940,266113761120429,266113760596142,266113759547567,279307900653744,279307900129457,560817778692274,547623101763763,547623101239476,547623100190901,560817241297078,560817240772791,560817239724216,543220758712505,543216463745210,279309511921851,274910928015548,274910927491261,279308974526654,279308974002367,560818852565184,556420268658881,556420268134594,556420267086019,560818315169988,560818314645701,560818313597126,552017925607623,552013630640328,30507002302834934255472677865918667,3723878398533908715133967536333,35421856170492501987535,295012731564574974149791953,309522645737434884140306642,295005647204103767823323349,3367337155829698736959615799510,311907879299243541086212312,23909610725211147210969,6174249178,10469216475,36780085469,38390698207,40538181857,44833149155,3490025701,37853958375,38390829289,41612054763,45907022061,120960507810030,116561923903727,116561923379440,402469848453361,411265941475570,398071264547059,398071264022772,411266478346485,402469311058166,402469310533879,411265404080376,411265403556089,391704363136410020340699386,391706724319651455163306235,31289353326164871090428,33650536567599693697277,394124871286943072905269502,33945864629959086248191,191337842970880,200133935993089,186939257491714,472847183614211,481643276636420,468448598135045,481643813507334,472846644646151,226526510551304,235322603573513,222127925072138,508035851194635,516831944216844,503637265715469,508035312226575,516831405248784,2525699939344351588937154498833,101210296595,3050428136091370625695794991380,2476177510334501902959958921494,37635807919851809476890,93181881081063554290827707446968378520659747344669,257527913381994995692802335,2079965361398734984301899256097,276870726549865660946780451,111947714852,102820909350,110876397863,3050432971794649084212494340392,3733767402735228284338795843881,658865096222756303902982649870322852565291,295012141304800008190693676,114094936365,461828554846755158853521711,473913975381508598435877168,2476177510334555939557612818737,494455678061052546466844979,2416735834053376898483818205492,295012731600610359648588086,2060145022143449308805405741367,2476152119350389026210031046969,2476177510334592010144664064314,113021456699,82956423484,116241895741,102822875454,301056917940763964056211776,24989077512599129068293972283920705,85080409585215455019622469322819801416,2416735832577565334771339530569,291385511383846930658562379,20771653705709708026163038458679630,461828554846805749273661776,295010370147117758516138322,85080409585223917500413821525277938003,278084965896596592349352277,33650536567599694778710,3268312835528038054057002471768,291386101679666085457367386,102823137628,30830500685095895032031022117589343,102286266720,113023684961,297423793991242605182685539,308311653576219430940381541,28042366043830084112743,229723062631056051436032360,478750269027835068952154475,102285480301,112486027630,37783490022612003590515,301050571450086497807700340,308304126367774272855937397,2525627403204806843238224007542,113022505335,27747218134252147839353,2535609513438380717716632736122,37783417958417406103932,309521760131528172886528381,3783299521305122794240196153726,170161387127468202615645079795671437700,470287788290532664729211270,105505984903,67797605706495997883648211980384342411,309522645683378482124132748,301055294375075096216506767,2535602259293131225968621687184,302266286590364541470970258,2416744297419774144189433155990,309522645683402684265075095,105503625624,83086648552810605844948581005076337050,24015571433298488652639064568369563,27009186215327559356828,302266581756288517379789213,105505788318,3723877189608053071708579172768,309521760077484981921517986,461828407236833154376339877,3763492480381354750471275680168,309522645521242297663721901,10304702164991478401066422056653230,111948763567,301056475002715806500065714,309522645683343297752043955,309522645665370692764242358,2535602259293131206185198064055,10304702166201142054406405964435899,2535609513290716715134036709824,20771653702081897369456455469699527,301058541308290038167736776,102286004682,37192671763905632932300,111950074317,102284038606,309522645737421677652578767,3525801946881099906468214346192,284130628156466261864092113,82956292562,3525797111177821447951515521491,37634727005355653272020,301050276302176920407773653,295012731672674566863458774,3723878399419406515654096589271,308303240906033340366393817,1881880445346907620353327534554,101211345372,302259054529800367040696799,2535609513438380752900200042977,297430878405763610013012450,3050428136091370625695795515875,2535609513438380695726400180709,2535609513438380695724521132518,2436495720376259463441191571943,36749283289814641971691,302259202175839138057359853,309522645611292299977789935,37634654943360616010226,114094805491,101209903604,2535609513438380711117683921397,309522645683349892941976054,309521760131528172617110008,3763492480381408740881655828985,302266581756288516842918394,309522645611314291016176123,3733781915305984538622387294716,691534197451538212190534726467527252087295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15058419886727198537281710307722599611989439348871329030391034610873095316833887068736187302740850986781497572564760235832558788727360890186814043993809107045079922527616435836349733599653190489560504212338673134591696648256341774096580022530776800721907204607492541481950311419872816822993363904150670020373565923096584884075089253951554048101989463909958147283665589223146226801916797888657895954266434134280096298189598410369804660624469722170335916208438409398619642626190708648213721361450249614638266127118505826089307032422253031896610199927859180929892846282852797732457059354187506740400669157790833914559472345179432272069165734222624331307872865514626777190811467083683452124669815670124644655400956583801302844614391634120415684279163909970109564199744111617952634371928727803612056124055942147851456727122861603310892269542707666140572230268889873590751192735262849551017521639583600638300472161673636609720228561777144678638539062234574473191558708531631057737033912566599743981972622835352963339160514243618836341402165686818517820058606277008551494158964193791928379167837510461401146693784130043153329447548807637828901969380348880368098151418369886684820360653350275482197062037122987540526455137559906556844002316268565275185405710097612472881310654805733533726284273383574564828010365494259451860036614283859106758778082736300620031325532158488752287817052373439527969760412974283446060852235598734404330642133044136601549226636154383595222228702970649232688369928914701616149115308988121629858473635741429866283246142506706558478889278356113851503562414897431514226821672492952662545721300540588455218186373125841191498842767740569244959130394892093111615607931288116978882574309964641613433386349491473991996150428497289841710303456974432159650860623770775656090159144775631791381375115238479531154335758358996191770564496748505745794917905650608341057004166659305316212806783341190404093451350597658595324626894705942618127357547444779467731457145249786411926228646685622005337417011655422586203658124910522377585953691461824502970339761077637249225193977755295369726056274652089440562141222607470951177779040851745848947362142956366234318291473995193097542912051118590718405934827188654948314462840775524265420847282403327510381851121094125940527126239709074201958628734763474483598253769257288502918638457578661177652523819970639016907549767709256561276246728197259605650481704169577264767986750490567126160614277534661641971696266903529118031875301835211203587460383750513930246252136139233554750369397490131074194483765829324753306858978275834070068509879750118737831996888787555516635736922753182071902398973338857505249974287048143297485217531383151867393460940913293247481351050443586128817306303985720977830249395468214580998251143504024128821871642875558147477278965405097044116140856696213591976356324174869766630299059225106430938018192339330594019710767239009727156411457789105764259888001337578599958572813599008474158384498495790333492844818182452560023110233655372866110198685807674577777912397468243817871410463477538407658122250136169604104267613523053714665298330186227232391370218762258573108492297895431028170687656719682139745622384909304620600092118612338093738018575376058025615594923945685453016399728504207775727581895285781642831906898374912398975946260385630838978817434432097021232086785050482156061520350550475381460076706777016050861831962207168207842366228318675128999282269388824281369638277293295474443710666317304334713326975319829443725236484798865750739814256164917874088429550722738606948937505497971449904665812872825769875822838265573247995754465293439507905001300153341927149965960584082129383829309883298647653634398309040899720435450845160639754377272479313688131380908051159860510522463328188539946570982552138477769783184251614202042098568882289332186211432528179131217244621857004422312439038143005740843300955998055060571081361399305475149690801343667405112781371158826098026379381729618017482475979630597981089978285268094156879481859800417722219042718883965747204868758636833578755064788127362899230471518218390060538716027385052508595837145284493876445996102863844941860662599374970172242252915407749457684482821541606270776892597523866457253154399529774483411766739111661965877663771306967037811369721595292838562052016596541021349751918378607841751955376389003439836923206113911979531874905376663873638264472578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36602664210315653419522,101212262915,29856974740725743986936139547644420,696982703330798953933988280747377105998345,356638134624984820550341133,301058836456188620449813007,24989077542822864908519858592584208,70456386216624323759461067773664432660,23041728506159402222755218484400662,309521760131547963826410007,111946928664,372358007887384040822149658,115170382363,297423351269384840449135134,3050356800613450062417428124194,3050356800613450082208637424163,3783298311641415349487571767844,30992789678531565876414272769593893,30992789678531565930457468298039846,116242420265,479948568225676996370371119,24989077512599129068293976579412528,70457359891139638563532955323616924214,115168023095,3763624253738522702411986768440,3050424501049680358194627777082,116242682427,3773381483992360453135567295036,3060338910847023991884305273405,1938453072505124126963317885607733932200510,3733752895034952956850417570371,10304662541229516724192954207572553,30506011848043778176258150432543307,302259497341767518455140940,3783299521304960605267365433935,114097164881,4209150892753042071183292895826,31073919316944844212372974356173396,115168154197,4129908222390964493305439720030,1257898213499594034883698889313,3723877189608053071699988222563,27585315141253940271372237661835877,3723878398533908723922275439207,3723878398533908688737902826090,459410555597551108461859438,3763492480676610742045980365423,102283252336,2436495720376259463445486867057,115169989234,4248750463800889492696113746547,3773381488715303467134850044532,3367345621852282965716307153525,3763492480381408725488492253815,111947453048,309521760167611944681116282,3763492480381408776077034001019,36749337333016075899518,257527470516024240295744127,2476177510334501825987165655680,3723878398533818651929728488067,305885979562621034839184005,309522350517430315079471750,302259497341767517918794375,305885979634683029876970122,109799772811,249922448552422044946299815446302036623,309522350535497504375313040,305886274800611405442912913,24015571418791378817272311907095187,3723878399419406482655862362773,372366714822651027402134166,372367305118461386107785879,116241765016,36749283289818937463451,309522350535497500080345756,163514598081719703039442622885966910111,305893801864919384413311649,34831632655246777520803,3050424501049698372594478256805,162185288738393533331874391573643825832,111949288105,2466271563903663596975080739498,3733767407458171298338078069423,285340734711801393967174321,691534197289090745499707799550777822417594,680645824944624516937202231289189549871811,84416120145519756447639098199015985862,3723878399124258614864468775630,32470161148251430589136,1377629194593440915545604265296652741776081,454574999821002989960434387,29856974723800339718409370964759252,37192743583977506771670,3783299521304906568672933286615,696981374102783361978372380764608531010265,29938104371886057809117016161915616,696978714916565614411619260651752140182243,114096771815,84416120135592052156078966266611765992,2436495720376259463439580762857,19959772940113096557003625862894315,28337117550869238256365,302267467254038449236808431,295011108088938300936131312,85080409535713575534448343484636205809,20284846164662158320711406885868276,15578703124155107335238112896848630,23041728536384761322409794609124092,23909772878986988360445,32321614270791040504575,232139437269527187454071553,4120019207563023184390914052866,297431911243254763545629443,37191554706249824998149,3793203037191682791817545257736,3773395996563116707419159270153,3763492480676610709047746138890,32026394321216353145612,470287197922664710911759118,459410703171527897864082192,276872350151616307126080276,295012731564574974148907798,3723878398533872701722326569751,10304702164986902995967419068748569,680637185043761743939122031412482794525466,30506011840789780536690616122512155,304684728561435151883965212,3773396000105323967916474635037,2466254643221995685269370573600,28558900523671824005096054224491297,2515764992124405384157941732131,2515783127635229254868411618084,2377133843235266664079709704997,308312538371322039957984039,278084522940520851268703016,2218658173032152683010557219625,2387030109256474025168583267114,2466258271770738362762127217451,2515764992124405432545580159788,170161387157173928150219507070226404141,2278072040624667082946726859566,1393962083348219515827364241484561250259759,170161387127454901184551946952273564464,2466254643222374073399976661810,3644650234838908650420291539764,30108185147923100734261,32173968282603196322614,33945143970446965805879,34535439789602838221624,31583672463447323906873,29517817253581004346171,309522645737445879256585020,31436639013189729227581,336094070185633119124132670,355439244482743809409618751,272040779628476411782599488,253902021312832249476518721,454574999821002981101966146,308303240906033340366492483,279289906697023172663087940,1257898213499503969488221246278,3723878398533908715125376586567,3763492480381408787059264885576,3763491271455481050856539722569,35049271596843900279592537636475723,84415795567524424396280674722102874956,493256788495342665231176525,493257378863210619048629070,4159626037183951283645597422415,4278468280955347790035913347920,4090301392622498481251604566866,4209138803052015969734732485460,4248709354123799555275068379990,4129915473879630650048376542040,113023030105,105507099482,475112864947218479671546716,475123491568991181428036446,106579530591,489630601404366731524510561,282920816586847326348252002,282920816586847324200768355,282920816586847320442671972,282920816586847328495735653,282920816586847322590155622,282920816586847323127026535,282920816586847330643219304,282920816586847320979542889,34536232493511633539946,30255578934535570723691,34682797512225863111532,28337333750042583896943,36602663928806581244784,32470161148247404024690,20284796639806441709977091107197814,454574852247070182097589112,2505885652097600298778958631801,2416677798529620899475105158011,276876482852898319552910204,295012731564541987458782077,291385954105665107338072959,295012731618624756815860608,2476177510334501907366596383617,2436534410725430145565474788226,3819512132756706180,2416735833167861145145346495365,2416739461273719756116578145162,2387034944959824541287104648078,2317670402747001198388252251023,308312981777792936201655184,37192960029468036305810,295011698492852656843920276,302267467019820483630142358,2416735833167915194939288753047,279812878904908069674180437794372588443,308313128739189992433128349,2476109802223759500195002422174,93181881081063554290827707444311542904916338021280,295012141268764605508916129,2436525944407211570107343934370,264782796933714012697236388,166172485977601756558102564550025909159,308303831273901288814613416,2416739461273719729718365950889,295012731564508993519981482,11151717557364347468139342801340338598374806444,2466254644403037751711425893294,282914765478284221047968687,411048357058066173695497137,160190797717480926928280161294508757941,2228558066273847025726294823862,3763492480381300689674970960823,277154422952952319775224271699651990458,37191878778482661954493,10170294133399294109311005329875657360950989786,309522645611320888086336475,277153854956322717085961296525457658848,91546620897,3723869935315049452601081598946,2069153403604909313644324564816465576989667,279811905220486822755186768686405522405,253227345304788505297110627480798630886,2971262836539134610507591455719,696978715322273223973710376501422668944361,3763492480676610673863373525994,28883300214535773545715035251446763,102285612012,309522645467100146088776685,24015403004543045831202720606360558,3723878398533656513547049145327,277153449228916991009379161167478526961,16770857370669050256152377948602193532389823476,508966625503837137563948022,5575779819214125518113684805828328997649585147,24339961177118137820708011818652669,10304702164988673919436088834692095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5154483602037162863943699585326166525148575089964713807584202623292750324043544693356335889516937600777471538713285806200377665630184268077427331741068909232253210383759546052497706483985690049027246567629340482822888851551394860097386529731001830312740911036542639916250729075187318302051500850952597864388484805948623089583248794462164758601485750622866066496216070824020599283533952923789853370659741921896098291144851310377903203948838173142555141901586886307835624358174275393621614548178867533815565693467916817301501396080143405219500593442666588400892965206766047706364726747225747832626003713408600330375238630181282138853308645136014631667784642373851208130354044410102729998620185957324369165037105980708857716670981190689128906958189242758303252557154639450422880352854567260436802732329057521210591735650438574466614120443059140155631336680334915454696921186057088843988961606139309410427319728489006478776607910997370661020262215134437652180958111435362060431348207700371162710920816423766829655541950035418348792150794894182628198770585514902925373051739287993637960223570424863609263303333520498264991482139393745940895151494854442790139815079942050148837211718489683579421612145502772665987258505199055822649849682764206081948106408205322538463685442331760057358626064384202504670172360150575359039021805106978754032550376572947828667341065283756539491449034583374962737691332547570992114119125724581484571243222394152530171927139943752130239412689740255928642604059402906255435810761945283607604825460593133464257600815271716426970749018008206790562791399137742429978799586585367692117887293893362814072252611864045305886327907482420610414094594537288310455773981520928262515403629777545740070456810592259074638103752258070547777395004073298360493095105778902821195078035782265514215035074973549514431963492601419515525710135889173582703722006190495059359275297773110902866416493659887264533766927661690275425723337929294049980964700485621279605306472469514499715764221880395249838711435475960051212485654000480837984140764805966801135027127065046746000726470482351133982167119578506751541612697464419190130799557476797204723829494400954664023504312193182662015331653977968476956908538568511464628465938104787432429924559730093342992398824538789058693581954697083704460895808752668311118474840671592181142396356769119149876978030253312183390111594341090566032023926937735438911515622826334062106500624704977734622622437314005274800293548988540126838600297200553456642935099891025317037983671693161969495293420540614528688676000520159255197190409344877856256128393530350621806370342729435937679238472477951380861726792969616127227515068623034082841267310473127598438728063682433108257012486014089224715305323012653262157456154288630911465360778769392546547619087378494929478322127106825556206237979566756132801425503182638964695546812008668517021805444331766058127441878565038394496058128014561233325368953054338389920278907890531974203631058906861247088582709307648721010438784566948955608494961046779018897086790675617882982384757391307005597121830071253789044871827811538949895793971698269937970098416604908387175769220802634265822585089071438326845048856016817108729057749598719110063058013101336532764433610415817155906569407003996415301911172784854773649776787183454943271355463924747759624442168223078207948189764267719434658612712818927135358476485693525199036311332665929399786382417149567578948150278974149327972686318188583123927548460687916788444907467693077808961745700970359329489074936538456028013524444278750256651169938645996335196960271866549983919925982777291093563024136920014690962029799095564782688064190598864516229216813031718975965835716905539767157252224661541969317877218602182967674940070910446476024586721350327900236645416012086699164670111362649232481554594186575618255510728366236469130505969658962003797055404951345767753136691845107774158535853962241912829681950577630072538822)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416730997464582686614689027072,2416730996431510964296309412865,3842681951956134581177951196162,1248192556024252897750059400435963356154521565572305930,460609592719251970575701003,4159633292952730481638818845709,279289906678997778231399439,2218658173474874540779586458641,28337567983399742739475,23041728506159402222755218484007956,3921925832277013384419533460502,32173968282603196486679,80427868072397680304756257846635303963,3060299007143878265346250642461,61149356139072222536005628373580256286,277153449228916991009307096971806905378,34535493832798366831651,36306615475246240863269,286549955535177423356171303,37783490024808610927657,80426732138609165279380033112810230832,658865095573719212305854200108931993080884,309522350535433726526886965,305890702469599640033039414,95841588279,3060328028448395935792596390968,37783526057994817868858,2292346735076584550212145894468149568476220,3050424501049698372588841571393,22717170333585195676965467746669634,3763492480381246525530747343942,4040787420632753455921579234383,3733781917667456045622029194324,4107742508908418136,18662045389798590186104371927848026,295011108088942715088802907,2218658173031756291474678879324,696982703249649489134464017534816590238813,291386101679666081696846944,256320609110236663533704289,2317695794469326204028762199138,295012731672674566862410851,2535592584787124932802786137188,32911838036754411623526,3367337155829644656380692010089,696981374102783328122250460749541778822256,295010370201160965587342449,696981374102783328121069797064632454517875,1328615238961551985241418645183443440243828,85080409585200949090504828480282989693,19554590255808859397610801856681087,1388516896887678726222996641882120607732868,1312271051200812583571164243902809201710213,1350403942564537833399225782042702287705222,276876482852898336196400263,164178806342241250217923298087833441417,15578742729772703643040896451089550,36455018197933184128149,696978714185903634628921937929201616295062,2436495720228595419067758449815,277154422952952319775224271699652514972,1339506269842911637459223167849955852293280,297428959638095568348845219,309522645611320887280112804,302259202175839141010314408,2535592586705766480249178592425,25714123101295973877070237177899863084182332897270429345060031,85080409585228759254296400410623382723,295010370201167567220511940,19797899952564673418709661704131782,276876482834883922386097353,28042438110221288936651,1361289658887129440048280389664088835232975,295009779833293012843762896,33208084954392925541586,10385811996363685016678019982038228,85080734113695610434880810926968804567,19959772940112653781115855713047768,2416720116099134423836301366489,285340734711810198651147482,85080734133484510092530887390011888861,85080734113695610434880810926969328864,259947093583189105867265250,1328615239529489181629569740785372501120227,2436561009897618968197820126437,276876482852898333780481254,24015403004543931401038843736167655,309518217906306064357266665,461828554846816746537981163,30992789678531565876414268742538476,29856974740725743986936139279144173,24339961226686310250395827815453935,502932032605588156948681968,1238086335986491268133580739825,301058541308287839143498995,28883300220580402643788181124977908,2535573241236033231802486789365,309522350427382521721099510,229723062631075845329589496,34093618750726335108349,3892234614885201898028365321471,4143813095423579392,85080734143402544010713867017989526789,461828407020607583086941446,273244834714925284021343495,3763492480676610735434146157832,3050424501049698372593137063178,24988522910625383073479552463049995,31289353326164872172812,3050424501049698372587767829775,18243686561005654557808087485114705637470835988,24989077562165678022353925388408085,3423140386208716057,309521759915285021760066843,305892768649057679571948829,305892768721132865795921183,3763488853161210035830299432225,257529537037775644066321699,85080571794990405781694210867874370856,2278081712621519810338830161193,2466267943767591090154230519083,309521759573011450078991660,455773889440793453876876589,10304662541230549831941871387678000,31288920883831541241138,20365421138231644363140675460994356,2535609513438380730910772794677,696982703330798934589699265315005591983414,10385792168764824173152388099904826,2535592586410672580881959851323,35273309543754053522748,67798741600669224645452894423341995326,274454203490631046900323648,309522350535433719815771457,24339485793635942417321298967958850,24339485792427016597706669793252675,295012141268764580006499652,10883945258840714307844104586024252085280445767,2227012519653604516969650643044061765899592,2822654423304230979103673423177,36602664199287515419979,232136189759849295519192396,232139437269527187453941069,295009779797257610433041743,24989127097901136677734560738088272,301058836456188616423282001,577178715886279451109385750502753301632339,3773352469772257303688146195796,19797493857452180447155474391045464,37634781048553328579930,3050435381382074904257051628891,36749337333015270102364,309522350535497504375313757,170161711735163212030488837863302501728,1901671769201714720458137408866,305885979526585640750290275,308303093296051953671116132,2535609513438380704522493203813,2416735833167915194939288622438,20528215254729396253992505972135271,305895130138592277502956904,2535609513438380717724418381161,297423351251352848142472554,93547479525076172403227897398994100790558969566575,309521760131583148199023986,3050406367162404153156858975603,3050387024349290319090063021428,2535609512847994848568916415861,20771713134087214659384079620969849,3050387024349290319090063152507,37635789863667294770559,34536394557122156008832,36306507388855183971714,1393962083753946968701547770598058430043525,309521760131563365848552838,166173459731331928607828339608989144457,2436557382677474330519436203402,2535592584787124941598610724237,297423794045288006176937358,2476149696628070683185024570768,302264220284781517201020306,10225109599637741990550980380364518357369782053277582628257,18662085000253069805386085647259042,2099763938661282206735015777700,305893211515041631793321382,34979170576848733148583,2535607094700991528149591102888,31288416254140858668457,2466258269556732706572237542827,302267762492004611255801260,2515783127635283298063940064685,256318840042486368486102446,11374665109683054191172298726012641869289231794,1252388663997044768903163283301146961122740,295005647204103770776638901,295010370201167567222085046,17688162846152130068757161623688632,85080896432399606901774991719746803132,3723878398533872664338930374078,34805427028982903952681496392340927,232140323415804269529699776,2505882025615091126907235734978,24015373314535170207209913720804804,2436545286334863663240038782405,34978125583382422361542,162184964348604985494857252019271505351,3723878398533602450560311924168,149555675508627120747522684244203804107,2525695103493445145635467236812,33832128924828120125821589575046605,33832327020619486815331351280915920,33060384707474399073746,2535609513438380711118757664211,24988770503469386293974805406062037,1355847134777367443422545915224913008924118,19797899940475415060339222150616539,2377133843234582070754981975517,4090301392622498481252409873886,3783299521305122776650427078114,411053226980487224038823397,3763488852275532122114085492198,279812878904870586479869875017007011311,196735561181581219042491285537764316662,3723878398533818590357076350456,11062323983878005439937385392825665416256591358,3723878398533872666546276144639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 454984671570901582771207321861178845173558290838555441944941639198945722712482778611817500905009607486749774161333755621878683020857231289699210494016295190126546526630897302384159003998486814481974972897821025335020405528800997920181905898374471850420831807837158392364445639747351904439501916172257045110150012289488530879246776426383950893557726152296789238538977590536710549939204626735418161496496787536858304415192763639867327198627535361262048651810551724252486588036229493235482142896455007072968854984439925448611520267141144247004721199276866776188893129249625930580582161513065140630768934477131933117807908443615217165628055111301000264814536932064110703973508071602530822855307622645826655300860272122693056528732835655652733496951184996455707079296354636649629230581258373345363132120936205094898498801521264505518171407577993233114345751312273280480758357682223910095080147477197682355132533762849666909852137105161891242875607987365514246285907883835340053815262193825076356242404196267960903755141299851006964121403189244499199490607774050502313104231518413564710643533563123846164971241388726333969249397712196282268749362733412983348915370836269369001653863944483350056342313978409819467038102555994461496764075869229596267825511822664541251211033356890514820294959820234111070235563200825898191836958550002751926381023924271873268959442227412977149071415438640477201443770366332166599580743650918297972520171322262573542419375435658578863042398502400814149209577341568047555770055593053765023747377614679984423095708998608772997085640503606510955606959902137051223990348870753010512368472562771212547285252682523032357896156069169841611649759789374371179679025716843275339882840798961297265139144921325130495903715651178971160332250246513050597853529157620765169264358946392780947321575716507418972213822936388589590001292065351260464416012098819585869796555456054117429391399891533833370145463277655134268026748113281905011884554850077367424147269109006834771928206296663899863844365774324225766497815187010228596869206474695402257654050010841964648444733738178489848838734858089893466030329134357722192789799275366665415663673614857789933390595295193731709471696007486876773000993809337553175192231707926759468595392055172449907353630918882168930750429313047565255192850033179393331771563039225848930723537122133137441362939832407836331472325859235339941130003240278107078976819322296704268921122713732608772411306064884435155469585207164277017627265144047919018096798348645646693919358931092872569515229214847266062249198363407920205941698951757035599668600608678436494281977103241239663284323165720528078149718179038968835577429639199680369512375756955197341374139175548091620595050067718556970238318477266665472881466663125372317590984700940977633488852509441668794508079085184813194196609347003905200368472068657471673100689312472030475127468931179490234196392834306106624002378509425007848858969364255186791850220475156826408969829263215592455464395360155467275520816658039249261092772127423178076364152398728889889404584752171595738452774855019083235145976981242441424124124057019933432868393051296465280001102617804292828385219310733196758370652127298969950376631658475608140118155558259006337510343216019066457336680991747646932855180271021866171775295178341293085212400515810451262562663937177314002822610727531573294380118606266585388800679486022130504702392038902553428247384552216062810456701589375422268014666127576116779884758072233334946815215307055252439828831101713226293966042779162031898658925581407199042841188020952768316425452757172068080393680801053164571836483939693756430941297347667489771456199609550608933911935511723388522024833392123447164274221488474550649764678001576310584306061997203476712141881562)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533872664346716018176,205375867702510262222590531748359706119,1372183347169914212200987860998858359084552,3644784427818549221708359276041,33797822254624552359435,276871759909884328860096012,37634654943364911502861,924931777783629687219590047155542843048823326352021025,307095494705136548119057954,27585225980556892053241351174395427,3882326258719940343936451810853,32616690140372225660455,5709682301696517132684382637595283649372755501,37192960029470452225583,35422018535405181605425,30698553024673011177012,3050406367162404153155515979317,83084944741267384262372136243547477563,308303831273912289031689789,25070127922849597955970112864949885,304682366567314857698268840,1339510922952193268810845148136952515532503,309522350157142350796527356,11062509097488693951017125307846814380531062527,33945143977044304172916,170161873984468820345710939664747960203,37634745028553745438611,170161873895341973368088050569901512631,4017553956854798317,11419370021325858296950643398697539360118446071,307104351286161486278301690,680645826161727554313344410589044968658940,4594082886394812413,3927605124642084862,2307798318193467005684236163071]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32184978491984828617788482303123422698576396166732165398881372772195763707869365982291535520711326577545457325049581652108363869631091613663978938651020671378240966355582837308903721580197442458246251767238089550416236004074700962036947682860389018574540861178408762026731481927618790316927234643631696144187596513915059473989076186176076308823146400993209704838533854952986193415223280812743716673575882050071909339620913270225274134183021392370563317957109343328854560660864427086585786545521955175632171058827545331335536476471952913916473905151463171009152034366857621177377455211270749039540764894191565645094474878343925073306589109811126321272010094697758109952104403971087387164639485670789352310650514509429332438561312270092863861378145851864234490053288140572991335447101812741633618811023650918405094071411143537868430577291652726581485472147471344346486359622571533879918971859894190887199167142453972517539169292096631148104117275965310584514400604284979452566129701543130279361421249826178548632102464581502168264912387184522601208173169432599442763288556289566941481538612678489600409888403708724898609076100140792668360873540941502091802063348076349492779900216300860944239871341042100249466680819526582657037755864735814619715908022602847264318778358938428381977825008361083299576974783732980987311783493163584048352994631946236130963619322991935777760165269792542667591505936051186055852354984544346860370038837691870300175869548076068418661011522651040988565203504938000745485472434303294188238653059768974977799264611576132869281995357707296835167753500897527891115143993545503615730562649903051448041524288949164707351385104019578372487293142429209817698379335179005697875779328388613858771138756654113383560628181079965597523011482872954687237814245911144615605466560539829157816579608006634304532713073570242425944149570178955768335164265296155420541502720714799827592925021736041509382502941640777023171109412473893212318846643017338076302681738437148950625808534195983318216901948055019572477539467632156668531516115629913506383343169858051619782003110842382184177957133158349508638710405875800406989830114290107259614214702772929580534408806539669481153107148122892829840206142357116661188481272229837545803771802132645687219551198289332886179261989878425146175793697359791751806378261201799254239343429634493072658994437298817818435393561597147260538908097052208117559309286699248373044649260886098051476878058099345924116293074582544533961713936019733985330172589301712964690887709949141243478949611068355783347022833948664888960875965946368963334293905543407197183945219290700842924580353909564819586508257946891594335069846382568654719891115883449674516703200902172046482771328444901115583540647247828100478595867806220165806944314106380092460111203669110864419908457303076804212159594590079192467600243466496609616169286745173066385087106371652176218622463458694487839733462091096937074838336974539920519669863538119503608786413001091101973821522488)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37783417916627104864257,37783417958408547637250,309522349994931395518699526,2387032527107716926675613653001,37634745028553745963019,19960278086147424687383575307229196,276876482798848542256011277,295004614078322860752017422,20041358196074371364461795717683215,151133585935835589569189904,459410555597586292834474001,372357417537512892522469394,2535609513881102575493447620627,309522645611327484350404628,309522645521233511772428309,279289021235282238562310167,454574999820965605759784984,411053227052551430178740251,2436495720228649453464509323292,2268179400643084937144448981021,1257893376615922043660958734370,3525793483957514632296224036899,170161387157184804940586969613832558628,2535609513437822187798076266533,3050430545678742395942117087270,162181394238419629127263435800323299367,3367348035571725408464978876456,132938378350957311183242123299696678955,4129922732009214690340228732972,3783298311641415384663353432109,2268167311384726566704895465518,3050387024349236258299932612656,20284578701906152033814639065143346,10385792185696870026159227760056371,33832327020622881016240913838643252,10385792185693475230774514389129270,33832128924828120053757393903425591,10385831803403870788840456084297784,10385831800987052239343518724790329,20284846158609854566378692655388730,34156845569442210263649387090319419,10304702164991035931339861804750908,10385792185695836269885367168309310,25070296340730316931745904729921599,10142205168611741242949953351456832,85080409535713575534448336886492698689,84415795567515960144007297550290393154,252582202588480234453816423091140696131,85080734143368688774363780433075673156,80427868112026271033429461185101338693,169496691514600756586147933799960254534,70456386216586847059251190246918002759,1241490983080968519200789682732888321464392,1017785366616355736772187849979763398216596598760806477,3138931042638668686165800436755354380098185255366554753102,658865096222756300276205136945853451868241,23041728506159402204740819974920274,1198451699891823006217954695253,305886274800611405442390103,276871612173769171545462872,9317956058758073430759218042018397655946250032988809205858,2416744297419774144188359546979,11107099728096437515142092565397331026569599079,20527700224519485812100455857133676,2228535088418015971499210840175,2416735833167915199338140571760,276876482852902735050086513,309522350283243140362934386,372373504827760416759912564,11419359170842272013959659634659552577517000821,170161711725196827278437964958218066040,2535607094701207700931704887418,2535607095586705494857716996219,295011698492797670254876796,308312981777799533271423101,2525699945690716108436011980926,10385792179645156549684050672261247,84415795537755828520043395090938599553,2139382856949714265776266057860,2535592584787124932802786138245,37340497948865331533958,10259567954076958505642082991887990240126703752,309521759915322405422930057,430393531643407235837728907,19797890041790804217986280237176974,1938418523693103515270380496212275793893527,10884016039567200543710345540374194136205498520,1328615239042711351141929650579851876243610,2535607095586795531661597350043,2525695110135119790055116445853,308311653576219420471171231,309522645611314299606603936,37340209683300512241826,37783489987422799665317,696978714916476429529413804364936370362536,11374665109683054191172298726102713861836642473,285340734711847580704872618,36602663981590121453740,3050356800170584100455439964333,309522645611292308568742062,309522350535486500937537714,232140322929415510847559859,24339485790008722218605243905120436,165508034357877941549763662685065451702,3367308141019678070733075486905,295005647258153567937763514,631635859755516942799583328910709858900155,309522645737434879845341372,275666374730057602871630013,299841940706251253621758143,290175847027696876595222721,163512407106055497606972960848680130754,291385954105731089848113350,170161387176995472346557823917351770313,309521760077484977357625546,2535609513438380717723344640203,2535592584787088904016773519564,170161387157173929478655296354956351694,225993748123297664182642430146966755538,85080896283817784868445319669868370132,2535609513438434796092506740950,20771713132869729046109493878724828,3050424501049698372592063322334,2436547711122496689609221282015,279811905220486822755186775288039217379,2525699947904541684425098729700,19960099764746243782605984515332325,309521760077504764539869415,309521760167611957567559913,309522350535468914121021676,3763488853161210035821708482797,279812878904908069673603906664735578350,309522350535468915193944303,2080055731869835063319260601358853244459252,28558900518836120726630940724336886,10973219025011673613057445697631738572217096440,1393966072005812017716664023347488868931841,20771693310119853911418778222074115,85080896392761338715544414417597962502,309521759915375181712627976,3486193907448908450652113344778,253902021709162212166834443,19797969280835569518415182232164621,275668145617477685215926542,284129004662733820374685973,29856974723799454220641849069541655,3723878398533872686337485445401,309522645737417289002293530,3050387024349236269293706844444,34683914569881133914397,33183923690242615170442493933328672,1812555803146926324958976579873,3783299521305122741461758974243,3050356800613450073412544403748,295010370147117773816502566,2535602256193555731454431828265,3723878398533530359980925163823,295012731672674566859299120,84415795567535306647334745246839347507,34481265074602114824066930897623348,1393965406418209002295562893294806182664501,1045415228786829455761797949068030960081207,3892315606715947087957032311096,4040868417629307667988055333177,3922026173857911161597739407674,4011157856686458541390476351803,3852701531657929866203388451132,4050771931744475763144120211773,3931929687973079256753804286270,32129238419872409224308235301198143,33102794100192273748222809993124160,18243686611517535381830027159321738590411757889,31885849523972140216861078991051074,1045417887567339584087673761923824240171331,18243686611517535748265115081422649414880794949,10225384971026902911956422817938016696509724255459987298630,1045417888541014099398050326985730058033479,8564166793420803048093654938728425091928103240,84415795567524424396280674721834375498,295009779797226828402891084,165508845783010271029999256279255357774,8564177683784798918624673400602329491743906128,2436487257009934314915255261521,3723877189607782855722345994578,290170533230531735378205011,3525799527258447132141183703380,2208736510122649265711853345110,1388479678179248478311899987806571508799831,30505942512520507732433790361704793,308312980876996044913449306,5709682301696517112872505862614483629014391140,297423351251339651318585701,3723877189608089100496201881958,10304662521891426120983331533134183,2466273990020326920764349258088,19960198792695831695346800077248873,2466271563903627561578576091498,411052931922660649335396715,2416724952245188803124070226284,20771693327045110696104533168232814,10385792160306032874743317551552882,309522645683327902709422451,32210368003878269464707326762228085,2535609513881012426525422098806,162184315222353895374032518914072779127,305894244460641159907744120,309522645737393088470423929,309522350427382523064326523,1285058431381535315335934931806830628706684,309522645611279106643564925,31436620943808122165631,85080734133488140559410610212701116809,2278081712621898198469436250510,33102794100193749559848082237036948,297428959638095574791592341,11107110601842811461836243899350617855316990361,37635645818847963879834,46773628212513748399704158986458145880950144899484,3763492480381408787072150280605,18662045389798737994244142227528094,4209285085732682627062359923103,3773381491076774974134491945378,36601583168238294178222,1045473720985308705425324419182185467091379,299841940706057737695697333,299841940201654579430201783,17282643431280419404746526927559097,1045473723094946712553538922791255473658298,162183098000445252827989659291618384315,85080734143402544896157597950016788924,10385831793732464303987615941827005,3525793483219698919139366246847,30830530399284500387288126004828611,36749301304219057396165,10304702135968403554446448228342216,30506011848044368562140501685606857,301050276284162521898293706,2069085621009909248112654954242737271904720,1901675397012191247867096078801,4107678717906164179,33945143970446965905876,170161387127454901184569965761446025687,11419337386788614382577146148751693884979943902,3723878399124258614872790276575,160191122354913103394714178018261080544,10750244244124115613556375569443665707565849059,287123632921345231827787419304745277925,8564145012689565923378682229689880355033717222,257528799204034895367739881,7552712756891713281311940932553330266192906948998160652780,3763492480381156550302202993133,302259054529800367040469491,1252388664727538367075573450689667468892660,297423793973223808626891253,10437935793404986206101029232556688203568912887,1350403942564537838235371818403174439131641,9220415135855777749669430827325092412269382716045643684346,574732601542172836364871418992261672541631470937250299,10304702164988673883365509836872188,37783526016212301486590,2535602251323164881062425795071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 552104685024356616665776883080977753823535681058614788370593784185751028752906074205906531901822822037992786380909481945973821136921142652408896326608948547394273142452302715815268317942474319525081107756509631734775420152970213545430403928004613697565134469722548003110650362254020775710450263128113844376827942173050591341914964594731934899882130808031468222416260508721830216321458047062264825738464298639684918727834587202528112992574023043046983247169156208027355955716956850742156542051382492134165936009618252572965665359127624417452136614244078502426625938301357670412364341808241847165314416657415168672135523415660187286158532588153197612960576855436682911025832684619284225896876601063972408806778133520796662859091810553239847381273372764358578714940625772283445067877968604685473986415009819739115951882869800550560766450300254741056550769096364443848711507919743439242580557465150419935825844725432190970194868297105541033279060283066924904154918310741740386492848130345062398540180622895103031877324316534834556613282595843306416951703768707784866111157302805298747670228422133514407261979666066823650353112232319023658077192075900219234679159665683178683463408377253029859421499374388827609971329094046629597427141607348113837391230664037085253072912034837700426225608236580314678888942046341459638820240795301001619863619346798086045758380184900488548103473050605306548635934663193054457374851089087216707784865096996631541702625166527862438025611554417763287990934381846637433557531078526184707409497228453060905562967154484422989843834026541245332576428529714673897094144460592836834288128801643682304486538971559127246089377381785012142949557602188671264486885560411949219104088457490152533112914142663203455065054682507219707181018195788964342481742343099090615924215165935873251348022356869477349577733659018360148234214164700323706299566789142168228344697056170438391362486514505106932354057157068423914452870463261201346780326291861858210801538711294241854135022901145557271860631820418428170621161933309879441157585542619711709938598643559105341561401616898108404307270234183315089492528577044420353692880823219937317034438571043281737990396656715216148949051269703041643263268329242658788078413431479309329676557971632736378830797041012070629355461517505185384113546730336441533389738960954861044462294931788023805760544103528063292618387049637930917821509990467387067430285673215262949066531206709025022097367875266320910204430621499349495480523814333399956171347582495245242166987345215421108655096584068428848010273677406651103284353708486811256345480691158190865866622530581451252653540798517262873943824578629793726593626099947133725213783200118948761330693947239347332047054432226246840573140827711968455738060923181066485810134457868219772850524321094904528234422216514273743751324326320445121304731876963239220018178018646576865861958399125674673580612018685057153382694435649548780382509375960785934639744443991474375142459577295621211169146026357892604091586143422997948130415300667520336070255088417555009136331556368153751027587824366745751313580255874188482002051861961362858432105497122495932228962353017546688542964052370433586827006776993159821860649856847223608986802863958897279322922411159198729517846712276008502101091578113234041267667095516101683977474322862895841569426064746203260571696140650872901140237770679065699680876217600886504256396806751728432924204516083602688754897722575411175144143271361395925195037648577214348414796817376590695014479563184148024381221331394011089340373033395073684236170927969392574116553629965768308893663582812870848929814485778045719283784666652066336763820784769485403296820665240449090110707468436343807916319560667172770481261522817904920964126140941093270022177565528035656924662120968631845410871623072199188272418267645910848683857937633893927720596430923331898583339128342590317914868294108427372246679676493843825228632921624666381495174348479909227484428503075250149748159154612313858202256180412358138302473676836324228)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535592584787088897419703753216,2535609512109836822241314642438,17282514685516333725197937416346119,921962006456507968910149039603818748306626229120997897,309522350517430324744296970,33208012896797813873164,34831578539479455078925,309522645052762382226627086,372356974671531139325008399,272037974534283957713115664,308310325320560923475384849,20771653705709708188312414103542290,454574852247034997724977683,2169098254481609867387779127828,1267801733813949064304158611989,2931588309728621241824291494423,2535607094258377719380438391320,162184477422205975481192584299027634713,170161874024146974818928713785924262426,3723877190198438989235613899291,10385792179652536075982462998845980,10304662521891426120934952484346397,10385831804610435641393031767038494,2227012525819863090485083991588901069462047,1355841817540865734381935587041538048268832,10304662541229516724192953669786146,10385851610444499300870662751722019,20203696703488673520364641367890468,35049241881443711800614141754645030,85080409446521439331226377345578441255,236623354943004590835308113878462896680,71786750255154611560057517348058438185,84415795567515961472821514555293178410,112909565666949860211867675157979405747067608570413,1125538957013644744832694192788707569857095777743215150,20771653702081897117254876334660143,2466261898843615327814699457073,18256159483010440717150310149134899,1372183347169716012426652651279290286774837,165506167989909960657036322374332455479,155537363788559827299395370977836669497,9817854989305323991041999526206013,10385792179651207171816620146727487,112544190219492214267607110804187729817221080488513,574732235899089218399341622691308926377406235463064132,1393962083348219529123186785736290755156551,297428516934256595875502665,2476177510334555939558418127436,308312391463996776758843981,37488252056408374024783,270827720116710870238632529,1350391974319635105628897405015224504064596,29856974740725743986942751649831509,155536227854777360888154419647360277079,696982703330828668123036808334367241247321,304684728327155587584367194,280502669871790268793133659,309522350535431527503632988,309522350427358332196887134,4129870738606087869005743168098,85080409486188720408187519901994621540,307102579389785553017772646,1285060426521840917223159052494453521685100,706470171562447216413640861789610167044150202883644016,3723878398533872721526152501874,286547594045691218167339635,276871759909884330202274422,304684285605361614123309687,295005647204103772118817400,259947093583189105867463289,309521760131525973862292091,1393924196049983499771498646203650098371245,3367308141019678094922330577582,2525699947904505627032187017906,307102579389785554091514550,24340010752750362258767647353641656,81756933848534357692519516704634182332,232135009168210984311364285,1851340784626054464984206805778353072544446,2297888753102674166295080213183,696981373615975810048128034555024592476866,257528946796050267701942980,1633514880913130091047262714618770631695046,2525695110135119783458046679751,1238062155109366094078000536264,290170532059437488628079305,301050276302181319259101900,165507384894864844945265952432606911183,1393962083753946936060550586929083758680784,2416730996874286876269943757521,1017785366616355736772189087924638386875330014583855826,2416739461273719729719708130003,295005647258153567938288340,221259253295808386007866070,5709682303027043301730011855023843929941482201,299849024472097771527084762,290175256731939309749279451,37634672962157171808989,299840169314399425172871904,299849024472097779043277537,37783526007417282206435,2535573241531181121590555876068,252573441607618231214372233678394137322,20690494353107233696700559842613997,309522350535479910310222574,307100218206544118195165936,309522350427382513131166449,305885979634685230510119666,301058836564314606005328633,276876482852898320895089402,2535609513290716609567498672891,5709671410667825758235521492866316734339259133,1393966071031850317244644310608739181796097,3723878398533872699523302988546,3763492480676610742041685400323,10385792179644418643874712011053828,302259497341767516307954437,10304702164991035066639934303804170,10304702164989264179208858186849035,20771693256920623927917406926674703,24340010744287881575528233358891793,232139436386788674066750226,156867484299498982837296319194938219284,167502525319324692124102191981284432663,766339488225196793230414168614073304172626587180506107,1350403942564537838235371818387785034734588,168167626293144642125350187736642231293,30506011848043778176238358417939454,276877220794718876200475647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2265927434148151979576202967860837996066201806666891402708666622917966809191153684511353766606076608410355326222137470623225409115003312839093482218305378781952330220037254617176642492671015272132346947809680215723568128093812001476917344501884220854909331135725871514812649997286659552796523815178984638982188617287932457548899875469008385084966766203869160487805449675414223501862034712497265130837671331573027726485985776649579970390947844479398137210780127384483441444031971741010500281904949489788274339257684102770525905240256763622577768556916022618980134482967611192167171075626007570381445879557686879825556230378776823190195213267469113028504823317355642909904783921713961254958892755450396399912084653431250374315465081038580390651891347349479645727864011887026112520091864689656243105087897293260808591216430464005801727428738145315646203726327443252054565023170394845310599754706938913040395568705826125900921053330754791612497691983250342452575627706269265761876969743696203532757886983426114945675605175121348544896113065330347600487369651308364912977962724505891498003673429174461890960692530960062434180137253420748671459430771360424647353510126790862877844011374454952854743500680214072862223705906653065774869291595115993351661681946564609634160603335458149689026723507775566706832097833791945626458756273599580108215765352164212593705095954768169063608790641173156919303832502421919498768382508426155432777689858438339023434288686809634583204703194016553801647915181101327443659645312991690620132366221814698855877410404680988220176882482930863283791338727352988733684949873920376401178165970639789618277873707624538189144281990218213190731052542137419605840051274596050815654434984635597404784430426981245270938241914703957702838176184954168022013355217853306878457228200828681886347202967086822093076640763530588888755858497305173282097893347030262506992254853239889035648274578620392478583894949507220808038610285534480984097587081572858447032712852339994083296490121415745551894566471448744429960180233637658544720206500822020470241031385246167109197850022247366787784328854680457675613096427749168102282912695869089075247527382921839417828651859010477608396533303853225452748676292809146636903824949780216783892762031883775903820653096130526931271848037472036295464801202323725938263005705554857877841344219655216887043987690309232881709030310195326071930678444085505048286875094567344220802184539507197996823486306438528682193466534410000436797036950434360499074680106419510942521632270300972095623783303747554942197738933029383384931130361977821044146778621098657101471715848632826190106230885586178018733523403788083717991875773200452485375247110716094915503397995940522835204643303402767154510845050702576017238178472574702285645899339053904760420335552779936798912840533967475794001895463403941937970942683927985653478838837718083691416159724176108709046296823145556620201562606670358601718549173676902394428366460702000644423516669689531828800990374421473509238530020079861982741827659567342645769105731920024573991515832416385649308702484812395524059266415359460577623981504008387611432371475538674002611953828972097442039181802548117407772597950937617117014435298212123633229820824585905012085015558169284384154148821208271152533701237762568821826648750419341246567259878102267405553082593773500990278167609424229209632067421715080149047800450799359735128882)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297423793991242609478179840,165508845267977643415492144741516057612,11374637887092645672324998302598334830964907025,3723878398533818643129607953426,37783526051396674100244,3733916110647096601501096221717,1393966067056379186639483287216212420860950,169492148205331934383650076477307755547,696981374102832860234769138515367879941154,276871612317917347922943012,93180944319081497982880971539567451175019683519532,309522645521136743473454125,308310325320554328553397295,19797969280834093634738913020615729,168167626293144642125332160143993216331,559510118846901304955392687907894054144892947968871321131628502381,197400175209253154515704488907918056819,766340949726834124133332590199318245610627479062355326,51428270668639054299408985016082738853865226007758415135153582,51428270680611675712423741722007325003477016504779814527213042,231612340687011471050974055135524135008493935205709646222125868740031563079166,51428270635706672351611008069735527167069926775556128996498943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31334009465593280275857498285908476304712648449179157894969826740755701875466300634473086557215351316429376041643730723014646677489636617781467967775781851781758166183505204099980079704743530292047244305659919418260567572808340774588474744880653119567009218982298684383722028773513427437503581354406257718266307912896526221216051626979629250289100953345426018326085490410421599654019458319617614580135168321664872742386309032204810039839211392959806961403529275009513121509338058393103987728504947398655753150350323088162665093654076614166072945938052585372457700402316159797286288497358208379908102976607682037957330698155636918119968352750552189973907852016424880050503301691315901346225550367369467054800627387060740966250333321052404687502347311957780507829252409121719911612427946515456487583026719715214199762399758425237354301867380438454001900197353546577182069772501671384074341258385549112653346662088931123834711410941455941675411771363894208330301896236923447740171416268578271595587069349326162326332547715742442163596663350676535289941909371010569436426162584638425637934538834189549434528440683794455213153143478674481990644747939788560187722177302675734990379393828020065211749465007267482256576643114642006915753931727658337134744795553734553581975333149174886609453889476327509309536143904720753713861525526355365896245966746726687744159640873971227103720736982712765354084122435251621498832854990482409802965265377404390747138480846612052640909966902712477247397622282119804601935692945993268092597514863483297228523126457838873437260338696519829163932055051087420832385395517487733255319820444279663854496914603553926747710467377639425228585098663271229083507207393812768543406985592733782787578250405329917377669453138411092954091707577063178633982380833380590349022511558225757792981414220676543681644923231473085378246906906877852401265420860087435485717204327151749393418973464495260097167491718857261606545184728036094842178803896916988376612985512785393341812908154811365427647297593057004750236366967697515720478132562179859497362845420985122710297829261915209573808710827144105457749214703441535486232699272245974298292541718365606682061950342374554275797244827364034055682389703012841873905952636939947336213606411243899272883564562625883720587105723000485825244875386247730023086710620714384531000512508780113732070791179376467782337158315027521855716692528836116011596317382053175495694253809608311649221657838183641031201731553791400435117811130900126503302613832349036013904981635460206017329452542995635405722596105170189556973234891827215351668805954872103653215773315059885046144661482643076226276331388494152444435558746323089177417285979720355493877345780451577875787740035642875599946199076734143225397538911886747994910324707741526640369255680794389813285171313888351006565105945006319736685401275702468441626278462323925295762217965309500666226412339052823572942440902)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340949726834124133332590199323410698968117736807949,93547479214701431168619700952064134622947964788296,85080409535653122159773757138315386441,93547479481510056414246764012086399504579596558077,33945342142024709742370,11151712103540825691087999020226725076443995942,31140950614475461435175,232135009168210983774363489,11419370053895270558379731935069133942757433187,2476177509301538271429877997413,20284846164661863190820631143325542,309522645521136743473454951,33832327020621847998572786104049513,151547570192844431518701821428816453495,19797890041791246993900453969010552,2466271569954772120498770583417,3723877190198438969443599294331,279289906697023172663287677,3723878399419406447471489752958,301050276248127125394169727,309522645665370679878852480,37783526022810445782914,34805427028982903952688093462110083,2505867516734332337680407633796,20771653642838923983805648532938629,37783417923224175550343,168162920239263627772708920006971236232,168162920219455377775601363216286883721,226096285172231957805473676,574731505148205211423815578403592048442595414965952404,18199477126408141216500288240086497639870111638,295012731564574960190136216,33832327020622881016240913838120857,1388518230497209830032462206716756895014810,2292222449743672630152914331697530260070301,11419337388782212660513435393525001985913266079,34156647478486546852604745595625376,696981374102832860234769138482382531108769,37634745028553745440674,308312390509119293929660323,85080409535713575534448354480558088100,309522350517454505678577573,290177175950145438522711974,30107896884559181422503,37192960029470448066472,275659882268902548737269673,217631442927400348351373226,34535439787401395216299,275661653156333624854224812,232139881090491989481660333,475136182460442759760322482,494478995574276826555621299,479971885738901276459147188,37192960029468032147381,2169098254481609845396737531830,70157743640025539355388381676185171676929472110519,2099763938070932333387689926586,1248215938846057484369680519767824303773159699152773051,35422018535405177446335,1361294976367178526699416910607175887790022,31804719880721682556653394044690375,4050771934844069234673156005832,3931929687973421565516031107017,706470171562447216413640861789610166972085984663347146,34977837320018503049163,165507384894864844945265943636241457100,10973240797101630572086985925539460442811178957,1355848463355920025909220346241205811978190,20284727257128865654763457466507215,1125538957013644744832532052337196576047737834228719576,3763492480381300654498920669145,766317930897634753647636693268428619652175163265294305,2466273990020272877568820813794,295009336624980509334478821,20528215254728510756178784722493417,15577900838654786720336648629002218,493270070439323704447999979,473927257325489637652701164,470300479866645750128582637,493270070511390095652691950,478762960676014545556217839,489643293052546208128573424,470300479938712141333274609,3922026174300831204135430168562,4040868420433627166531104284659,3892315615719255397562290446324,15577940457572337426774320805453813,127614488228418078286394785477276639222,15577940472081513693895267054526455,1682483638330546918688232574334658287542265,127616029879760787607634872989960806394,16949611782730574608389738698751146636236431359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6171073800904288374474717013507199016234748434482738498644567264489548680055411562282513854071767946716118370766990794571176318024415328601016550105071141137608616752676044896507038301968560763428961243497331814190138626981601414430789659909813131562035066952245504404266864355473406796410752202562494332775928655423877703362241404128593748831823928931915255294523058501420754547408100793792530755615162711760040614155263353381462557940840837487084743540407687770178408174660400489370683309381062058744480268785488382615037246264758939544586997190166172664451911380932914094852019997298550853511799623813766240534464506943954703609775928274692486682973935702202837642255512310716227165639008631721331051534352782685940138608878782206920186007969635024429653558080086520109389890374924426507136172271095928212662119350169777904675244618415065704924604253919581419925253196736994242118709682618017872623600322412377608634584548030796840497182522735208846159768843720774286976653533528058172174061532830157595246380602815716071070055910000327283395987527967293559516529092110112479287772305505125758201899381509538172886300521955026499005644508745221859228025010203265668498341402684223953448128109594248841923855870885323054119217756304541025214936631148957650511407110965448325814730450755196039160111340070462491304151567781874457269937325474587086978031498349433635256869608448077948511734937039830706455596849559411426889441804130933177962534259082423741838956173599542636626058047784528144131906689020011993916241414531621452335164575485194696654037125336465247073736822712129242408568083096193817236735621730862427184741523474253014122401418615651878379100924635864522048399448251446185851767624917898364097436759398763718055302385593825765973494513648964064216014946445182867761107853233602581669388346308036532410564029228911865303327421999846890042066245320694735542693568772148390711070611212461333824936999862116475363921764361969680221470464504645501378940099480798150902611030115848267105532371797876627847805719424808559271591382452194977818081726364598968047577986613230785372550672741624711446426595965281789634317883026934822188973518640374427916851043105212694253662681465631428787263833263438346495466624783701743395749560098085699768933534943566185644891178841060329241383687998722573577893521518119413950184782523432067053859921611663780893656808892800096946984077584529721463340512656369110740942124093706975749462403710224734092296811711903395518155572300407734037395459865504227182980691363279671678415495296110284796931221541701265369100548273764390974237287884978130807454210705832170034862266618603191341855749329083845457861473698399322238972385911083599799417929743498063814295338597550349652382555311821132049420915397267441290807820743013979338342711469200944238389296926991785798510308001593246304696811910768174953233503041494092286006992159756351168163807830825205315863122051619442903875101804707358539160556578140058096489891770782881672553572119686195255261297325872802631287640199884353550968746035765488664939913204177843269590218246058685411435894962749516409808728576655376654553709901316316315232922592786887627808166274069146471780930812136905257915306870687807492682768478245679088301966309081911752372942841)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3882412094814658515212719923200,127616192158830149749253019072460201986,127615705321573701272928588130626445316,1677039119891706321648783336327243669348358,16771837428415488374720427286204427748330217480,8564183138939333503914941554267785297096777738,34535439787402737393678,304677641894839427003228183,6277856101157366717874136724355248327213226414948672774404,252573928623278292400632431446867747078,93544669299027679888627526033742124661634803605772,2495977296375096620244014637325,1045430516774881512909764895010849514725646,307104351142046298202448143,127614163769315770942289491918337089809,3922026174891271129682211676446,75109576449606548619027552336482541859,766340221295488978588484958836159526374489356179513640,30586943388243852857990029369286953,10304583307029900516083010196447531,441286260267961041140326700,5675490061173007274113811405303115720955829347543274892043700402954541,18256070345282983071697371538661680,85080409535653122159773765935213781297,495348298479488389457249816904533757201307003746392827328272965953,231612008904366922870235184300589347017570775520310516905016596254532714799435,170161387038323221750367610713436856656,301057655846588688633405778,10884026937243816481697589070641883358520156505,276877220668611490638078298,93547167004268651739895689222075524281123992412508,3050356800613450082207563686239,2505880815361123995161929884003,309522350373323924439933284,295012731564574978445975909,37340443892466804990311,518642755003768170244350312,19797969280835569518415182232723817,309522350427393520863945066,2436492093451136588376252817771,3367323858974046723131675648366,2535592586705766480248910160239,170161387127454904431341037914886775157,270827720638989863851303296,170161387127415005894634888052086940043,24339891873029890508270741239013773,1045417888541123042958391472658743220511118,19797889998264751588655474400469391,2436561008569273250905637691793,309520579431856258723258771,309521760167592153471820181,304677643065920479614214550,421287737797597336404729469150573939850742664478686195177581322650,278084522940520854758367643,278084522940520851000271260,278084522940520859053334941,33945864616762796941726,299841939787431176589812129,270827720116697672877875618,305885979634685230510645667,31879811257309774586276,37783489987423336538533,37634672962161467302310,302267762221753456221331879,309522350283216747520434600,276876482852898336198140329,301058836402119036642304426,280504588657459513487663531,309522350535453520957972908,2337507670063300966395765465517,3723878399419406489252126826926,2505867515848834523959157989807,2971207224918288568648252924336,10385792173607021534202577307345329,20203538195173783657722684865159602,34156647478486546852598143961932211,9980015230933755707253020429001140,20528215268028023045654385540899254,1045430517748546137995944670989486627004857,1393962083591578693910183804891782958817722,8564177690432805097093308310045166716279103931,85080734054259980406329507454762230205,421298987786077979595891038038898533776936619765219171248659931582,279812310759717196690323006113727816127,165507384894864844945265943631678054848,10973240797101630611707111811769702385456685505,137394892213579680765689947795067941405478154445250,1393962083591390527025245534849910857277891,156867727846904408840717657774124081605,6964234462256231617932774456098832233233123661573324415433,1328619227943772031500840053561825533796815,696982703006230871793214337769265763066320,133602992319113817930475676842904789458,3451189148037917379827543945113211448883733587721953310885268740153820,10304662521891426229021343541240287,18199477126408141216507542238104314765246374370,10142274488417794773575698454847978,84415876746694950044855696171990295019,9318147621066146431651791807781627626442556268919445692908,1045431845759607247799017204212148028285421,309522350427382513131168238,13203641920893782702312004390577990345501221363,1137469192024665187052910762356299349512576193062380020,3783299521305122719464814518774,10304583298566385860388154718003708,157530394208515795597996632554759168509,199398803940728673980070635849445319167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 381083120403836773806935536497939724610429811547842926307123284463713390730376586892473167725632388694136435912833751286293763300196392671366306167833867704463195188673562048768861628849433942235913738638322022675136946606282336772953841906749676640977948793836268792186191177337818071307833384971414784198650735833786845585540760152573156112846844312862959692660589469171476304353971506293861768958269263283548387165518974362198544268593607296814287757086867515931791438343284890756074690813862347810175065278067694965611217432840980684752886973877629250537988943295592129401546118429453838057200318242722423119091647612214775722717276316080006359628508341267300054320775535832726396155744414922581581958135180951906029353901445850874374284038420728919433248310103448417560175972264880510041825945214719416599260375825306528578057721920536944906401900171331492030481858937541820400935709255694105970317796379217578813951207528739573905255177022432998731513400099520833842915662892892479796568468441958397474206920246736949577437088342529424009138659660422354778177521880608831028817575800125882846757739416244143693677033682325436583767630679977519710832687398180102955011554421601083850720700787013603760618444485245292062658966979396105668007123708534251594760439755428998368695290023809023711041470972711802133315503297596880231512349508106246211192960399483187401781133366488935643587481870270380062541741086955541159660508190267321658598453455672644216769551544532928378306569536649182401545583932113843028577547612534258980752705366835427194318281775168510252780633377117539957001992704801165092554251860833675236889956130298683117568448224702586677576897275002100215640401180555331186200995102171144997870603968664685364325006060576247971527439005011062549657318151714299198207181614639304063360609738503318583347047504027848748168257547341264068563483727225066893252385947942794493401974599841243825359964132592708034533171774524292269213256759766355843821239599105657305960202162652391786931560673412679531647353668405831447333826856027481658845301632385871647743811854053641001102057791687783044510701416762148091529660817524476193506579536468215271635098117254119365051244847750316519275049436713645931266847013723968674822187194535050786228822656783565514063223007414634167698834876783431406417560933786860640249372039376424301730108673876222594227451803138154483956010464422472573507365955691645371627734368443670643858686210377313693912345131484602341908040457007237803469514862638349922906925909568264050514567402134421970670025207461391824499620648299976446781222924350037983899353437382598046403372811663389798167256553979849898464261553046428600599167025871309549544223446513654973455816715295296061472351707875648492254535574165853713479223285709899268991452636296226619448059346012124043199139078798326943350611608840003865355185415895827922711042643596988716174613421823768141750760846518441704012555641751340883647179671074681170869349733030200172685016390645628728318757557922318033230376054468801079933954428808285037132223624551241662542318469428627911318012069321660231929936921598152309758003416149920452786882216468324706120806592379877655707486690041636691484716683189541683508214115802853577971572448456936195327856511713054)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2416750341606096287780224246278,156867484329234935945426469988495008266,33945864616762796941837,270827720044578493034308113,309520579377813059704037908,276872350151616307126084119,3723869935610197326985517900312,2535573241531181121590287442459,36750364191117461692957,36454369591613561250335,2109681968446854117084629049888,305893801954967178574832165,164176939994121418006511519848099488303,20771693323419070944847826878734899,2327559415213290843119338660404,3451189148037917379827543945102319754442764229571788074239574265340501,309521760077504773130822230,51428246217545300508014706334757034775862688712168627218686615,6277862087102697815919763956879520846662925868184646886085,28272977357815627448099477023019453102634508978873376732650671385967764382,34536232493511633544095,20771693319792293486003939354616739,309522350283216752083870629,20771713123198322489190257431290796,278084375564744252951897005,2278081712621916259063003358126,301058098604442271745057713,170161711725196826983272036579162465206,170161711675679225411856825583197496249,305893211515041631793324986,86239034614556544972368269261427022335432602330044,309522645683363088961086397,170161387157184810844229640143780193216,23041659202071155018391145358697409,85080896392775852466333774888106894277,20284846164660239679069400882586566,18599866909474991029049165251107738741554193355,20771653705707346554660436861526988,2505873561363520493809108526029,2317700629729882789383269000142,282921554762881447602693071,2505873561068372577634639422416,2466254644403037800105506776017,301056475002731210129548244,9318494850471194658385096193285543123522896423430248113111,1339493639824192166734984476549376546710488,272037975092747905303880667,696981374102783342633197795423546388784092,162185370066125327062785836501350491104,36749301304219056874465,20203726411631174452483617416291300,20203528323086868904244343497303016,301056917940763960295826410,20528155833606477321852210735227883,1901694740268315196471377929197,113659136052763726396684310853798994926,2466258271918582579723526743023,170161711646008562710493877278934574066,170161387176995478250344712992152626163,20771693316164925479148113992098804,170161711725256067742724145966460445685,2387037363106611702120870585334,1238070616261937829774353146872,11240729958097162115303725133510286957830120447]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9331274807526422847488406738636182861940506170868885487505047246139031217138008281487935324038590125217993980498977229070787398481855552017618352296756216370817274841736924088225261028525456418037035347677362406236540989139899949561608468575396082152986090230896451616865047039087295673750539332689100810359816559632805902509741700989990964842214762739113032220486138712402241755059360228733688079702856801371808090555071667565207441206983818128846547894268939634431980436533240242637951723320815198992243166406244154492045569122775301415787280205301898844996046758119411980871493939787347062347356893102002860648410577144635306128162140676100788797720317713444737958371481674621494591336775314877665034451399914506360926713762643666957009810741197112398976667321810623017572972657310479763762159355290859057734547504608982458173680639118064295765277194883580258484269380724371836046479616686432639387097993828066636531499087208353120265750585302091048390358092570181742252850049332840751106568506744859429970910718431799129904847403642999561520041200434641205198779410695466966065840641939830207312723114314955993913184129756883391783925731495882659320441957074594234426109088919245402799956006404509452941281027614694632405787997954900163119374805009576902909765549740543394525792288834146091944926001192661738740277126287976541730341097411240999747681449059445489604229651349529523624376572330384307105479624895173183613081282930986748242553787462978264282659272294017181675252643890045717801319395651128796176852324826304234724976954114502898396705564339353112092290704107457233181772914882144937620622365851791712819095944294889738182801766271998033122640160526603526450856976210807835041351490635914189192674370687859698738103380548311051401783426564218135044785447746610538796557309217263113403069842061565852471755133721802556444387791511537572869064733717622085271048952421417916673972878590616603755977368759479453093899141555157257392098906964960487074215864072365497655346043876191057171288365312252452849064357709140950949223111302019637030379316581942020061523744613524168991829533479516885652107696902022655203836035092657009015153561736829499380787091453270945300040383591243604837207202634693467378381543161628654037449472525476709095149972688704079970156123427555866935655502348982701132446496272761750510237677899655270024315565752594641856839593595872384989436920764566242598958516458429162524822016846801837677491535788898727894641149831788902618920367954279701048174081307948820823964490700923827836567242719916910154995560147142428399302526056308549606797888508629110504900692280408745429732258923180709074470658082336440962117294979335576378504724302669833532965013848703590281997082630121162021058680161375780669463260321359262504397714610584747289475835939006556296451402532280629054436683575154188587027999463086521614946275455937286096351019497132165183555502148258579509126979692940645798102517177204928537573174190940574509711202520930631116551039826561424446375394489127083479611713910310938687063667758271978341025976084)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20771653702081897495618820637729888,32174923050122514113636,2466258271770720390160628851814,304677643984516255468397671,1393962083753946955408824675698279085778024,1241477695019632956443013923796338701804664,307103760846235939496797305,307103760558005563345085564,20771693316163154627787617409705087,304685909207006681147384963,88066000864200967174638622512568631867370104071314,291386101679666081696851092,1393956766030548583309242237247358872069273,93545516749123960473783215578922249382280955864220,309522645683349901532931229,26566338247969645962400,20771653709336485052612970624853153,297423793991242603572077730,301056475146855194298426531,170161873994417072833943271585253172389,142243623378374543142021697936866419878,2278086547882454810227791373479,19148892559436278196900187464541354,3451291181373977959973080691237551014443913119638472539663530302809259,278086146560290307428066476,70157788274191020063704761289083801702456093353145,85080734143406167983456963770077586618,257529536695482281176868028,1143455502731183456435861761287048111644763196685427919,15416493386689754228425211498800336,2367227903445868810942252328145,10883961592393515176935653098496457722015261917,30505942512520507390133830403007711,276876482798848541182436578,1125538957013644744832531775038627776122556255750989034,2307797108825069738643456795883,2317695794469416295812518913260,696981371668339543485387276937086462895342,170161874024087737453767596959850308847,301058836402145420894840048,152214456147506049216739146477110043901,1393962083591657975272223380819492516930817,9655496677275328908412272786711813,152877447344653870125252154416424822025,162184477570773288781391506868415767819,1339513581002873390441858868240639137424652,303474916703537465730802961,16949611783395188794495026658153098056706204957,2109681967413458076209518748958,277159615279532289384752482317115499829,170161386642136465275227773209457730870,281713513864487812422706487,2069001871613310600236152527481607106995514,18733671399277638645817884119964966977184638267,2297896008576269410524477957437,51426725805370768604092954771255251046497794608217027680970051,51426725805370768604092954771255171792946214728421742749197642,2270491568369928554535625028106082283464020,3050356800613450082211859146069,2268138293475400806665931466073,6277862088932027966333967394873891713482468911787671463274,304677643984516255467873655,11419337386787721629733580431940304643344475514,170161387127454905317163075614732723587,2535592585820304750312342201742,170161387127464577461211380656019350930,170161711576683920953522681025149281684,20771653705711036353835141508900249,20771653702081897117265856150119851,83314157598111357425366296075711029729109050434991,51428123599956254282402251340333491034332005275048150750373333,170161873984532899022122810016991815127,20771653702081897117254844927321560,83085512767594247349213178063123260894,51428123599956254282402251340333491011348837556449575206397410,51428123599956254282402251340333491011348837628515968558736867,15879981800516015426330316594915378456697644518,231611678281126798083833324186899064686920633513145474441661771508782721836543]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4645384487378123749847353975455466429153414025432593155936890606069889604597128835637333718642613699558451281822144729874689771299126071850184057105309066941858051137595375255697891174964493581578592135244935339527723148393920076754801782201318036281530353205695726195134946806281508454109560497297335388780691681257654372444947322306161262406550242950075634807013376890089185487759602316588495051086959003462769262948371005975886213523369370930536631787958175173595975786641889340543892530871096826266146134810745220032762987601467777496786549397307425820880666282831925457936377731117857386687482060218157869563664349710790550398484648871408824697393752167311400679254912714853968788040739301260874241161253839004010727018392990681090310108853869584650728587731048496782840774671835142649622901551850900240050233412148593561900719487078331485574936334082709448191114057856214630569399077649059568612339718515148481313903048326352547995963946722172712108922990803022615070775660710344944347432304091075633292357259635743948029296060935979433554841706641800305118561079879823779627080879810572716569479236714750147537860212771377194632968896015738485563058794688555885687830093124370344770057666393977673243263066663293347186504789015302676869729838323942102876628271787586594066659101315171839580035376488992607743537060777214855332313397472758038567983795595694210341539118359736310192081467602771810120618859038231832163701147313167406924736152337330084006301563015308818392064863324240960180005609303512795280519464854024399936625192941180359536907983433473552350728793461282136803810921968971236455824147953043959985292221117950551077092254843193557350264493630166477246911814948670930426309119055327576183792170531328442339372330430080683505889486698739518442476586435546309776312377172334220320328849497158776631646845090623459036071710926723563237766774104963683533403456123062740505314365510146399653434315213652972333479087077360876605081178810270122353766019693001623267998840913786458201923927674788084799941867648257399767320614214780315601090728072345390199373390061718084450749377693282543741610604032308563089356973235664713530475493356488936162605169369623665803738203265950727172339139960024658281629628073666820293433391510882286650472966607301838273218134561517153040108321345009729190340336678598613897070824226845289311292025228923340442131448479815473790011296057654913195440574003933827895077014779228571366420257819796882606388528309226462017424782976319686200221492727656449918402569833367040020467545937322394879582851753888509891681709867985527824305416107215102686408179847421622786973188121989540630076078452503365739888220818736445415032134324926659337403826914432798726318963746952898077214037984695899707650141879962223458154387608694303830691927347910273796983462355821262341216277301503620403873396448470788092389315870996224820315449935893952531170418822603165375505442102117846221154096631210677039234363905938355344615800457285959569724127266869727198029348788927475454895037011424807498827718925526520011316130326631803885956485635680078369128694620734378808655777748)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3763492480381408793662777599678,257529537037775644066326214,85080896432379053391773967959612073678,1388515571878800519791148287559465268487888,20771653642839071557758240893707989,308312834077754950122186456,170161387176978552846058154232874280667,152370109874884239084774085699173937800769054877406,1355837829613123006331803457340462128441056,84416120056309486946716135049552242401,9318698385035215909248432459541208053139433716473725363938,8564177693091909690005890641115749244096784099,1089031195451081914549997559290348968093414,165507466361258010414559547928082392812,18778272889674375373541249253842253452978071285,70157788274191020145398969271999846500723602663158,3763492480381408725486613210871,2317695794469326204028762203896,2169103090184600058136874723065,8564183137609780959860970608509609967591663354,13782905965203840308396954663437030722856986363,8564166801397063270535745577554367375051892483,37192905966452840244997,281713662087026933195384583,308311358410205264472975112,305893211623070826770736905,308311358338147670435047178,305893211514984435713845005,281713514026667976542922510,272039155990699149617014543,766338758946249089618397888305273863440427541834147600,272039155828466208938665745,232139881108455801866954514,20528096412485771998985362654373651,19229883503820584066838328513832724,1372183344898086217822926943936617986828053,2327604146206774641489642268438,170161711586566885986520914227554690839,170161873419968162431595568488920393496,1372183343274710990420703569547681793353497,170161711675719122472751383146485786394,275663423106890615898810139,36602447773617727252252,19148862845247819802993957906949917,11419370061867636696852595951751422361840133918,232130434375680703805564703,11419370045916900747433605476689468086453446432,20771713063960809682045636934903585,20528215253519584936564141585770274,20771693301651174401563847221585699,2495973667679122206547114370852,1393966067056379186639483052987239349888805,305893211316826052109543206,20771515041914656020911993760261927,162184396411409803908037656135575021352,20771693323416709167122424749106985,304685908342177009932183338,307103759981406268281595691,20771693296818570590451874561795884,170161711487537727472986688580730496813,170161711725219797164158548074173572910,1393953442635971234255861840186426110519087,162184964348595311136460916043357890352,286549217611371267902940977,86238945395231562683280108851854812062137321957170,170160007824566649727988502188437546804,20771693319788160820847461108033333,170161711735163216163099988497472169782,18824344281917986357102609252230967,20771693327044077426245821416875833,124238924613477565415021330500529384516667891951422,4129911850349087022102288148287,281713514260855157166188359,3060299011276903786747347773260,170161711735163216900501368288514680654,1393964742534457083734110066594524107384656,1267796896192209237516976695121,285340734711847585269065595,1219699619318030950772357344876628433348505,18580846421902980633142356317579162,162184396351992309980552058704588973983,152214131628957227231124483407156881315,11151712112845908795969853706225105007651334053,305894244352561382026782630,93547479214701431168619674352892198001902269409192,4278474325141597772667568859049,305893210848275765781342122,85080896392741996492780444898810439596,162184964378319172034213272031303051183,166173459632335415518696378212869482417,2367219441554904835348055992244,168166571459259801213874041765312341941,249919852403992775761147759165726042039,754358463177783717386321809278725142528162882944673725,20771693325835151696646009111193536,766338758946249089618397888335503502184707216963971021,29856974740725743968921741038102478,11151728447729966010721224214453586751895119823,499305107032317927720134611,1355837161997308678239088634889386070124500,309522645665364082809087958,1339513580597145970206311195424099762448343,10973295252252468825037418166367798193607944152,20771653705709264871911314071496667,93544669299027679888627522393387519897126323529692,766338759124655051206642873467789248365894109011814385,51428123528107370639295362374345318706814753888438375762798585,766338757474378127778955284649097809725988964727171071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15999937297342995996409753702958932249868883147568186508922089617919629772134989775624685264083286087881454658748255869025302629801525579066789806193523911207107399739802958486630315502837762362646308871387979729895484416025957828793804131882273034609303758341421631233858639785410185924515355699969279864127421875241656873561689390355904446356112108926678239471862552599727461523536943306110529663379706136904607351354068104769150626921495927636034906618375879107916474803516746362877043373507180476187610256181980440869070105546277533782073315987315026312583130178033836940474967033867141363526534683868369708490311312773328850573073396354198273972423301542454069454896129026469886643655659829000082222768706624996870217608631594583292639956961096052288431267715566747959814779892737486460034602737176737936035347779896426579890257834914153610806554959393532548405615982741076835742172641371724274769427168204831405939295118894058574404890448265967023440326819642790230566134326926891724485580651825249007632037795917696994274043449193151551734061144043366345580151842140714264948956736877200764568898224985508270796839490187980847706335657158223105372635981188144393889122237491611302636734014222808708333952480222571023850545290853525676671019366579387707057897534953391284519829671994373140125622102361066686718321665454186132593723814025565448110872518515748194085281605184959995072974535691122141264789211004503363872417965704594487876144136318480567293921518989668258935931710528454167900977103037505379876338441744998676165423014021991124049504029283936996355767420651328701718549726330246565658782527202808539244241512002430899715271415312019724908699668146272272044113999414169711636355897409736593400550436858079620122460960336716236438253762741654838653900315907436571619274984244699940301068537231435891820510136453189143176741078291242353299969332562796219596953664827404185776784307671109258743015608768115772716870795314429683073385465936881914679695149002782769317389964331254288550392299012970208865751183919075591070317530350034930357058574543714164128423634712350765947753159668136113289151933835576580170655103768049309856142574071447382547082051165020930861345402491646491893497942115749193896350563266859427881082933298572839054971663766403752094110732552976227952507500534609551174678472801503625353239106501761083537396595719142009506713171752922325274359228096846660841277760033880039991116281387683429968142543259082426899754743585343006415647764729812099382725191310575464542948403335133219127053900911360004785611968823765707567136030342197527886424788849414398544385929262207167856566457890999270812338932006963435943075423030071369903814596426861883692805033794001387347348780502868968348522136499400926869452444839291255436457437134010930414827574480004103325718425836644396549946244573826985128105183651858075249194160537998509206774125990885050059345352527919629297499554030204805354720159806636806604194623715784574182501278731356100450609854664536541031934131652088963735441918634797644788612607764356732204112714049736930965816305924956658130824787646439425084821454712487104571051731959670977606211249744558470342631232385653841970532434204483891408050073528684432020480738477170299307313520147465588242945945)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547211605759048801142002520640957743406041180201,20771693301656340156448225863149622,1551764695848003534099956531090337271785530,170159439808148143691330319044497647675,1339513581002873390441858868240638332119100,143573906059424995436522984949904582725,70157788263299323919131843512095790391855944738894,4708209471102550563762366291651623882476783411237963606096,10884010601031585976279825414829134669454256210,1339484334579164754339614671350372730153043,2535607090125532383735942490196,8564145013355478223298180257337444841858017365,6964234460794819238041802235358240446922477626059955710040,170161711735140246277289333371252516953,165507547560195679483844701325791078501,83315049889292715408397442524427939409089304373421,1350389321056485097616539351563469281208495,2292269639852829002116023942870511641340080,10385792179645156513637660393416885,696978712644440504751394697443645699270849,1372170050994901727916611996568653210626453,232139437827973541248018859,11419359154224650595231343345338743225113913772,18662085013552287127045514213730733,309522350517454505678580142,20771653708127116943552117815126448,11419027014041464830124499281952619067782113713,3931929687973421589707434305971,6032608919385076403042938861662975744164170116131490015669,2416744297862550051749718403512,127616192287615812224497154483007007163,766338757474378127778955037023614875555358966926977469,20203548139802003224431331486214590,5709682301697815305945095982120036869661141443,1393964742452812406646964523553144748550596,165507466064124594363943468190943685061,10348792708290509262703721594113902437301922247,301056327392686045588662728,302259202175839142352333257,1377626535569432921160978983993820818975182,766340218976015414811669760349829670077245172831005149,1350368046998528688624017143222959563254239,1045430517748664940343983302474011792681443,618761141774405239079106001179162865122993056984344173414287419886,18580846423115005920092534415043055,1823251407686536752552838408773598990944688957275791387592389474722342597863844345,49419328430024932080826110214036708929383710466609390042786303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3150641408039313475858479028331504078710491754634180374072679802558558424033197576546183897507697358271545764507716214816522261730433886516013955984198623915299205763968272549997162407169281195746835038949897836419856160609864472298345286149598161797708065879390245397322364588152047078051033090538275642694989257458742476188138157039822124210862248708517476333244746964380757258787113460525784397504077561765936281863326695049335862158261018667488934027261899788054519692814842373785611063880788576597830198763203024151522163226419441472034519832836653225814597021701970040138857010904643492771280639347601050515229246362190695372707524301502281146263148547448628720130989878817726792601485258825151051750882188522531707911824419473028784146350742348967381692299717992774316797028423162017941406125157081419055388585848621054964939787065075435965514537127752410733077986622418197994854075786344161896542347023281190761961502670186313306296136349049737876449463208577832440027743342381273579734825342152292224645091845751916986769130286889884758072279999541344124124961728120614010142413179853763940649803053552067391201459742454693636048179076782984085509342211432250026171399463053071861509621805182129225749804750424872961639426564662533580964107963544050186862329512552619258371505170757632245136285786680212184404889250795972969791464070896419717771990713654255198244416389246912268512030904007839205753596955284868157724320653169763254840560712972568737905599089734882819333757399440038109109614859550936204313297778345067394443638238265463961169296743089272728782376199406889882377763612378473530373483389475930919177710450221588671558233208881004197855246425199296660233011393457730269312597649072363898246945624445965351696659722200359172394933324500121637212089641390541234119580000393184436187686376869355574711655435707607199315186296563860433647924467320740850145877580573519148978144949465700217204031143560986100409774829177051885907726091455842150726989644183087706278360854353883457823092372001119269319862384469983286494823808589435939617498921873531105458577087868801415651383143608129404019693295777611108737459507239129468998193357078776484484502938308926241395753673645090093063176007309797883941104130708561278373622715258954729505614304352582313216469733962415914103423364428378043752532017936464222239054052599745644548688696988341468993883273378508323364867161796875370739626621850924029465527149463186808194745091842976761112779624358699628378184004532618626659331140949059072161606803032725655398574204736772032051435576295982090456139898055316653999998460602768763838272926237999449940207124023815966839219023058577625561384574695862739987086461994048252551365692248872105557657863921228761934550511513263309998750065526401543540353152689273284056087693890946022050642428180628371499731852929572123565369742020077861626766905728821203528975121720439643015169403374982472631499416497046985271688399527370988646305049288081258739502103922339468011992587362964301586383825767045594520606)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272950305708852889433005896068035507988672689876687246324444573798640194,84415795379304339637605097185131407950,20041358196077470579637541043972755,2476181137111960751254120508363,93547390011720637046127108210019107408456245488588,93544669299027679888409644955328072406495388412877,93544669299027679888409644946473292968743809068024,766317930897634753645851811470420791839290321653378047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 478605118596222263694436267823362779842688677183608714061382443418668533221454929087719230262450096543264534948367865775212729834359058101273767305788082309762327284185935680247830486491058170196355330285015635085517820866210584361558380401031957791616185806219248349978224322416975874698532725809556635981397164610431971930076537167907729307573662984046017150560504938850932401897833348139968511207152620224179351481411338863940019835384219410495669380132979736779687928371437806885817140387266616179341363009452981494758580434898186633735999131641124263662601122090847703613315883763990396496591196288199220780523790625495662507425972743196110441409334252913314325932702827951808612406356176438157964613740874911303374507197664568169224934983196125757046846770344252888158950849819768628628179089899070074885342775156970639330542057102587633626366504550963805034881394163360296849060001315370749585017075713083801592678220653405249186951339544493705461961277928705643050356304828089685219522464193773763011052375049508385564320744400137130145274776872920410096020066467656144884636333360424265539981764830327177672042535824906395202188597896104714617724256237783350526418244125100727910959805311438767369552781510929938030127473084367666882041886717748516513789136395153834273832408116845413658762164181029037349939699109912948442010316232533803644003065540826661877135341498573512768717987472859374528895320496567434959311293858593524633334375380609091265521877355677354154171752113705614583453387324164709431698382131611714939723687758718287158981074793767366894520631511690370715032861532562426330170736123742941944778153936854870380934114530671144430930985571168324553650942369030697472939432072444775576410927557162889797110600109352038607144165224490047213941961538918932023011189230647348234844275779873742554487915623890332359384641293320287167337568767902478650251275095130003916509099875156617968295047286844039810130310192897387711601950669573570023834832809856199920921898220964383396590174676250880873083888406077838319535894189556477823491295660516264700148043807246600967436039890581606267268142946055562761560380809710469004762849148143260593868594218736480361716707238393484222649445474401371643016744060801458259698356531358710384898517278171865626110173434686520625865136108493506982491358332293356111881817892200528913402165808991633770908465818578151221721575696403777754331528874422938480377419562126822163049542553628561509585872951858910559847182206833656846461680447476522288303276324043040278642049286811361486436250749224892699358997499745308099269797162528075923668450780248491243448385690990806065595676386969412160706552550341629582657244996595694080420190010856483409559710076189753571877082184140869935060552469948025841140780)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419027014041464830128130486630040645598620740,20771693301654273526628043620101190,2505885650621572507310127459399,170161711556881717356112336488862067785,93544669299027679888379890864201063825084821449803,93544669299027679888558197762846223138687135165516,766327430836688813281338958502432493151305071248452685,766328526962916811458527611266057473085427582227098702,93546096568499122269984895498004689038981223853135,1045427858075619887006621982903616464235625,93545516749123960473783215582759172149612542602347,2535602256783437157868979104876,37340155633507913837677,36750039964923468754030,19148862829528684428380894310444144,18580925650067413773194781372984433,18580866232573486287597350386936948,2971192717808579287289848704118,3723869935609855027025559202935,127616029998616325725529838435775065208,10385831793732907764429124641893497,1328608592821474020621880139935701079698554,10385831804610435425213651778186363,34156845569445014745286324091759740,10385851610442138243741011269168253,1328614575321238522494210215934316895022206,164844231270081557963657577983120190592,18599866928086454966403086633127879384866139265,1611772695421317111137172450790784971353218,696982702843971594964000974377687752780931,6277772283674250041788112027358841885143772284831233125512,522274697893261446858845323,127616192297516913063016737640993959053,1285058432436388985455629214868030910540943,1045431847301258507080354331420068439436432,10385792145795233564399451903831186,154209028426805252017822859479105678484,16771837428415488374680527273848826177115532438,766317930897634753645608135284178938185906334349569175,766317930897634753645608135324078212905916741421280408,93544669299027679888379863058907086579025996328089,93544669299027679888379823161551062121872081071258,93544669299027679888379823161551062121872081333403,93544669299027679888379855805352168891249874283677,766317930897634753645607511339426300830309699522505886,766317930897634753645607739143363710424950172730240159,628634167622506078871802304358125698129464899256022067357957401760,421287737797597336404595675567753558996153521843437826398520749217,6277676489913423901873465072317333641735663949033526701218,421287737797597336404595675570413962217887548806716586160536071331,76737569289856699081030554731135247577898198427016122692709540,5149771101163569798117804477301765719806980944164209658419719013575845,57052578247684068205641519097115983035261518685794470441036966,628634167622506078871802304358125698099757965090902000625544768680,421287737797597336404595675567753558996153521843581950385911147689,421287737797597336404595675562437539627243200729373994697632951468,421287737797597336404595675567753558996153522728881541936579226797,2104868619360633120483112232882329138702586557210354185133330550959078211695291566,628634167622506078871802304358125698218588119604102360724113632431,51426725805370768604076620552055294390919160061252479784758448,10127496851972691210785602763544559908534876822458852093106,170161711160691333218214158130997111987,3451189148037917379826447818885210612589725321106005814375968630811835,2268138293475382792267421985982,2268163684311957701234832452806,231605383173952464286009430280663873712623713737927137509323957073223516859624,2535602256783869521033714216171,5149771101163569798117804477301765719806980940537432163538235156049251,6277676489913423901864821844852109811634617373026199448947,766317930897634753645608135357923560846423296230468981,1393964740505938774017878806535055207312775,1393964742047491060968185275242673279610248,93544669299027679888627522400471411903801517321614,19797899936848342291484760625655208,1377620553394256291543318514600877785886192,766336931533984541225015178332605368287371970904763893,231612120087193560418668329559908925034282338536017597630370574170378965265919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11542775115811091721219845149455420763911330121820277627342545585737182426974091824437133561966715086816714039190273200383703849695814979862698916302001683287319339019456204226939830872597412578430469052600439443651164894270472946329454855534971618289845045815831218743683099307982691545953670952329910614979599513524794424537744962694634680029213917917129593826234945280379961174816018273280653272268875531018111826873129314563382951884481968820979990024838993593967198648172631972562318675135348578273742840733329018824129834396996107768058374505614527872596556462330298116516722686336287385573497961871164008804171942848555708076810051251907305061142637535512884737736966700352721108560028655242306922595325183004612352198632803922775512915453316138119656408805185017021730649802990552703560598752792886606174054177118133923073235945282027584844365178874028978547411305061268261618473944529787212860565649725582986969529174329627225272706437736614098034067897478778730685615579003084175912942363028996229998438673030477633611163437697154179121398026023833442918242331442023474939668325012761857344251106746502112301413920238447863623368400764292104346081040635934131373647455150485000783740400956032616869698695844733378960211224937390335275398604127271511593125937864127171766371348136140437787331639121144793555440455033704842132276789667381691867727765016871451121748662959760487192130132012174839666971989717966229535403735742343220874979236078460252907792947126573579150857668006587109992983773924351278916609097341716370525479218699051641587575199521002333330538857565429768878666017469781816768537896842029969134388571930185928072409798091187726970277882545682791323324623881373580809104588593024831957241856269185028429512421010100397958236743249591291961042970386088303434295065233663279565391337676879372282400147948488572974749740114697699834834991229186213267659220705325529992328496644583233028666780277820453167079105297564642310960444279266025111722975294883909329540556756222259661978509883080009096318366519727512461456752713706331639236375122817079687331125367360440183966844109510936056287941019729713305651991498543269611787410297348781717478157419772863544375288201651981402969408610109819236761383232064896404121326843097729413492044852879242401279749660985497083523574367265553917063258424815984912950648827800902957392541093392185762429267216261925013878092079916525827847481415595714932872703002953290181219405240582130234955766933980408809325129243856916864387563614249825168766934025653064926736837913528093555150446206337422602796188022895818169277066128611873786458454543468582348229211795858414564076163597631922193959470973637992272212443926585231423395673159862125254976266814528666439707457176757444479433002992751565123995808790411854465869673506581603034524416676333406056627337336617519058297425518675891552610044330130304641300116891179433554277710474309995301799596288959599584661287872229708200152204506668224164906721197837545359066082873997244523044753116958910809269477075665817433331261593609620064339658121564757000587340335423469364915209357398975581823011486250625011002178267907866341478018125371321504411651154848964975707160276352890894121412930037844018342756200115446203544341284126845)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419027014041464830154726854661562487442157130,93544669299027679888379823164207501381268814081656,1393924195968814243651219421443136458895030,93547345410230239984880821503098240065054801047247,766339854715665164619096570804327055864271089364283135,766339856098311366927995205579541588768469502735068936,618761140278578842618872489262781108351460646623337815919746264841,112547045101493566166513856609285817789643655786260,421299789931011988065138416391468794997280319622098224404486860660,766339853600606125956143689772729499027148954928066556,301058541308290037895180285,9318339206395501893572395533209237767194120135848789716991]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 829085787850647482533217427537205397262340237820165736457427530357918596503726183340886638797897321892128480491952489101590970037619080590126217371918624037116037819463080121996355161538331512710243494862394192094773937902521261991511547376140522394199046912887838854907869456568168904088584117501736882835158253928353026706498403740933409566597883124512880249832590109213824367538095167019142776955392862572869311536939142344800838847579106855011859570357055574792634826460002655491853164204944633988975799596595043153092699350632658340477676125348180534885331177689393687074650620400718341582686246080940962627661718007077115309752758524624334651026748836520474458528697490688869089955576496429871107551101975024548143221808103592771426310849639913151946717176784186033632577626462859623631151101249461204620556212767952118782096640122469855668177327637545719032981050306645097049619445025058631303287453470118926608722774460513448021766435575497247486327089712814317215860514019861857150723696534349604041525806608728701309734042810733246487651526080293729631138146400233618044366254513186890183063702850991980501839596869396620668429383984246062073424290808148544266960357731880821064110566902275099336368762610968527483588647792333179999351161016412293777565225815095246768629902295517099803492193590080864162204657321829215231078474122824122415728062703735808972288895002653393960701254217698764206980149546607418206430037407239337723458796957865125030657019593359190496672695531981971305874554192343720568948914002648679835447732020883530338449030884253601939891843203041284398641960227322575948467124798725995590060102092740175797660752288079706095360531232274958423715445948853540551170085073019953554431499802171993577178488832169230371991326829212877940258321794011268896597811029543527513734722527128760084333518800343958541301126723542430832047810021529368768661245695544704735456672614462404210407470911356191432656329205342811996397261914136933916617074232192319784707175327049300952975388536666637000093681871295029118527281513567273601388630720193162649449721081647764539815410513205836540050139372499182602867579968597805692600012005042427857799747719873660923186324813921613477108116073179833343364381054930559964444520885105178397060228473650583786825178449286639950673155151305732986435542764851162674281036734886328887155871632546910554105214062107325262722839574586819987450266587911439807733436067462553200432805783293617867734510003587171012221608381290172806348390796341784257101499238598546718570952491279700435047903914969787680211250988349299131871507905853128103452161461072792195796724419228422111733085320746974586897229644711384439467188302422489998152334398901601149383137963139512990722729548293553598283211905339708809741431032177139389372880368911920883595943582573326345523617649559181)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1246936172300125031148315605062698527010938,11419353687772246091904397155545404949612376307,85080896392764966083299062066757382448,51427633054703948177257846290111296967780449880500707703828906,3451250039138749333768212705481855741206774299074975464459566016541154,421295170793304362032252527518658418182916692953385676485564346857,421295170793304362032252527518658418182916692953385676485564183023,70000468010995213560925890259538618000698480038440999427323254218678385565769709785543914626359046655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 16729114084674769401223475961500536602640864394830304434350709150003743323565285182642893320563568767841736717584332858107627389176238529549471847533731117059637182420890181227845497736054866102919634770664281303383649229238799373711635937309533464878433110852819779625261351430918061501617347528842580973479031469141633021499652052309587632344730293841968465317168795978758897170512073032477375770738977897919088537203255070287493938930902055418248909985028336369398354710426124044404167362846070630430535155944649612205309686198919259677231474194712910607180621799340817057337743992060911599810094505237535838982967347303534699241476625589898020282525712297795818980856113160933280500179764784323787869118774011970201248968434131384937726317558183556526644330032881703092640572697885395171416963270551181138596573716411083787723241938450502355386660117629548249804182920407524057785588713796176646592274447060292382977299750111473542634612781128664155921864450670457926908094869809596728920379753691727881075365332392620073699954929674789266729009737907268793001283472154001977358087668810510752448858944516194804272798304768114019661646791630655461318010776010218878419486144568544681489547658129844246932073760022517374705709155772326569907739455007833563683561590624024779174872192388570933471593779947326038569025448258564997407774529817572514527721120937831730435203783192977626747478050262972545040329272743998723414809206877126101137599525672386933101620412725066711315346579882171228775060996785927058453504789465749232940390647131524736188488566176074652595032718806891005678587802603230457141180762395351068597481771935000003356275675362415244150105152398474791129461558170496823362941960759072440268279923146274112246970457749145436731754305257116102753603788824005667637591206548283287303375492550125388036232878308493295424632438836345895767284374293585151345392962314062099579834423668062629687574350679512897646860483171018123385753266488424936982700502709484994707601158167681646819675481718526291261598576143053200892759937762016174530073285172285377484455294018561111648001351468504422732882830115981242793316672271193683232755297666092430250712804828677807563924796455684920567427550954761610670089136790325233425351310419925381657871132478380402820055298481050270441414695456820577117322522410814151818147519951023298102849226010469545178883233599403178041737150215165959655190397943448217424745053853325500851157856892124202231620633117604754488029993849211043204007488266570284005496443211314560438511835409628921516031841319662399893986670585404357230345053476035528338889551345193681428227207347472266286055235977404636928873928932426542621440333091183066098853625262086369384993715305250324813072058060803145336990296355409988992365919250797451464745270250204345143165)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [686226827128748290347226225743642847739182958641835813440808989347,93546319575951107576216310867583969822499023008606,93546319733844784364692612884377130365250939302889,766338759124763944222594734600842989500980239526704123,60266380950039560177595051997116524994387150999149865015063551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 746884028276294425669018332007380491351100347522879665085583195870653750480739935368575790591462242979120032157448646752148853351728596155209056375525835910587415770915520527049523136102325585573202093177820499898053320237298995284801823341329570688593895157154132643440017911884879329482919508731493307509334358991415935936745996506580304228459774148138076328495731006712119043736889293350732163684129015764885002219898397070093122407657226998998895010254837983786430528716331770169165201686906348358638900037303406790282758596383210333229065735484244926727131045980768481742380509567265894647189758333044815525173596430693225100268190233495494321548171976035008002996395340521049750916749433300711538938869477532132169373873196702829224757513237286880013381391866451233464087596934478987008114768331395785916540497484797287639659026682799033421641372837647922306002207310038038835694524763810567328848266093187266943678511950897171777920162486111484596526288365947859324376046731110343763031827526981724028812191141677240496373179492325766946493300303190761069435141544368325863212647040441980638262397104247601888255135930242044598396738558719359384090939684202670045480994257683779057414120259719994513856419142903025164489523398819911018395249236205992149257306483275754623199424367160590926219638903014270397266338477588158903798989637283644819005412581277476960041737614441857785928925582303791922567860483849774580203907950889214048381852965516243074087512906400171079363690318591087371480738350122639394690122367837055250067954295552785899802028095863243132051989124090690160230534693762970535730568171207461369472675433158452762385096530538708803467246173881582667153975991090091297336121886376863967163810884995863578951286060879966427468202229244636234994598951427999429751972352848133417111808389859300178133760552725714802140815296992880962176019801070293825784065334803066922014471587618057148776421550268033321515683149484387223606445511221103025789293207637484998713387607205624698640381510746069408479083232154972323974271122537748640553811600238519069775297022086186978062616409172659112446370390106654152536265592789774894167246496005554612361942937899972922177452321726196107827584045774785871727831234433727003049044666655440025047810986218967262701156545592014565443243030690080528694447050783269980104456281095455301763920203499889945219564172414390578132031302281497380740998056434342434696149139657467570266055683023118750685821970066450443571509080839997566127138166276992560904104266340178628689022216945823030810236929070629720259649487684887369208600404302746537641949092521875338744695436677312765520023187036200816573250256519432399428403766767420942827346416037533119495809597558914993850325472499134207037574488509721641047683232183223584)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393924196049983499771055924319491715937734]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 455 s18 13312 (Replay.Compact.unpack 455 13312 2672926113589095481262393284580439863830057137424485061185921332354432527421418133430849194619688208541551887479625907830729470159391670934368814041048885943646571243971133473407715470521086087268281367676779700071486043141608685229738843557286382316556097684183867739144018772917809482132415400335218977210815803058904624155240923396594657695620669431166383757663638688464731306006449368386504447789091583576521601569221296517229709072291637337355113715668945475163613603813501860463072258991761329325868046920261185850095940374501519234402003329802019748330743375373411383406838697090859307380430430591154745743530575756490278929558500705460707891355415494212655463350900437487456406306226777657378382706170741512836968632276057336260864578755310687073799762268588184506456986492646225686345132053500399762850165308127044155847658787090345978418105527994562414253323317035922597703633854442600799808399357664652791596921257621672590621711876492090396789376372595569284216914384338419755626770563716869230879356032408532286751081343842601199733512978327002319292554036525548667196276157509408181545495890395180834521244395243434786768473458946580298398734266397907369167495477619361601859536179851425776463873025060586026774622411335785499315453307195793835939894590475200549556010506290232498124024632875361871054528768328866558915166450002508529576605054004522935810207647195244964922057319975948834058621498861302338726159254903687672819186370770478563962216784074666853826851519718150848419657125018248024126339795472950892070463895598330350605003979847820942099824257336930156989244477536201350034644853974736818881745984128527028889415243738223938711865496086907236190660174268583189713670261754275685410123606732365393471995559107874930054459068821229035326582285261749057108788487619522725378502135121381237459377726776141922203777042085540399373287831504307639835983760948233167605327202822157215342214884448495565606484148922898670468934531036699205912372517082962963570739093080236412373610854408200154345757624558425073465615149671313448624045085639414219206665194099315420815720370281971335847310500106603314812724656836237699753275681682715915984511092942987569177772055797274998470425213850278569301349796116098801606715647722073833719961978093481404405432011817372972159975839660937591692561639888023811168268843122351323877312616176657540071406675942943749467769149739465144718216224473368698842375849610173462347644695488279184)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957601699658459273756672 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13766
  rw [show get s19 13766 = 115792089237316195430448824996185360901915427555878881957601699658459273756672 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957601699658459273756672 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957601699658459273756672 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957601699658459273756672 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957601699658459273756672 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
