import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 7147429601283) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605869319544422404) (leaf 92919001325701))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 95118293082253)) (.fork (leaf 95118293049477) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 86321931657363)) (.fork (leaf 117108525670547) (leaf 86321931657349))) (.fork (.fork (leaf 117108525703317) (leaf 117108525670533)) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428072601) (leaf 119309428007049))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (leaf 8043618172539877081226)))) (.fork (.fork (.fork (leaf 1286173) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 121506572230797))) (.fork (.fork (leaf 121506840682645) (leaf 121506840682637)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 105014166282395) (leaf 122608365592731)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 106113677910173))) (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893785) (leaf 123705863938201))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 94019318472835) (leaf 94019452690563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 125905424130211) (leaf 95119098552453)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643))))) (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 101716168335525)) (.fork (leaf 101716168319113) (leaf 128105521160357)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 129204227498147) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 130303739125925)) (.fork (leaf 130304812884133) (leaf 130304812884109))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 105015240155307) (leaf 131403519221931)) (.fork (leaf 105015105904807) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 62125695688721) (leaf 91880723694654925561987088))) (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437907) (leaf 93089501971846011145191444))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 106115288604825))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 67624059232283))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124557991190806554) (leaf 1548349)))) (.fork (.fork (.fork (leaf 33539064504349) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 34638576148527) (leaf 34638576148511))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551768223))) (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 106115691421881) (leaf 106115691389105))))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 42336231399437) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 130305886871749))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133605361344659)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 48934106488855)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 1777753) (leaf 48934106603545))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150562459341049888920) (leaf 1794139)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051105)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 123709890961617) (leaf 123709890961569)) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076773038304034852))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 66527500509225))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 62129722662989) (leaf 110016824881924623630630956)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873125))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 8855504637150434525356))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 110620845065368920025317422)))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 139105067180253) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023808625) (leaf 70927023808609))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211529))))) (.fork (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3457297) (leaf 3522833))) (.fork (.fork (leaf 3358995) (leaf 3391763)) (.fork (leaf 3326231) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3490079)) (.fork (leaf 3178789) (leaf 3211559))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227943) (.fork (leaf 3326247) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3457327)) (.fork (leaf 3244337) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (leaf 3522871))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3457353)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3440973))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457357) (leaf 3195219)) (.fork (leaf 3391829) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3490135)) (.fork (leaf 3539287) (leaf 3211615)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3359083)) (.fork (leaf 3260781) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3391859)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 67))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483354682) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 100065222246416)) (.fork (leaf 102264245534736) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956)))) (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646)))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [29, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 27] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 61 1 [60, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 23 2 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 53 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,9395605509,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,81367350284305,151736094461970,81369497767955,327691245096980,362875617185813,327692318838807,362876690927640,433245435105305,433247582588954,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,464033908625442,340889143185443,464035519238180,94567933251622,94568470122535,376077273894952,376077810765865,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,230921334984760,230917037920313,459649822396474,477242008440891,477244156055613,512428528144446,459649820430399,512430675628096,477242006474817,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,169343313154126,459650896138319,486040249208912,521224621297745,521223547293778,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,56109797469,59867893855,64162861153,55570829411,408630210234900743977504868,195736424386661,208930563919974,477245766996071,490440443531368,477245765029993,490439904563306,208931637792875,486042933760108,486042931925101,490440978436206,481642737930351,244119770468464,230925091967089,244119231500402,525629111111795,525628572143732,244120305373301,525630184984694,521231599505527,525629646016632,516831405510777,552017925083258,31947657339,31409672316,33021464702,31947067519,31946543232,31945494657,33020285058,33019236483,26576785540,3664450022650534889795930886278,66311590023,67385331848,65774129289,65773605002,65772556427,67385397388,66311000205,67384217742,67383169167,60941766800,60940718225,56645750930,302267762492004626020765843,266113224183956,266113223659669,266113222611094,257312835670167,257312834621592,257308539654297,556419732115610,547622564827291,547622564303004,556418657849501,556418657325214,538822176313503,279308438048928,266113760596129,266113759547554,279307900653731,279307900129444,279307899080869,261711418069158,261707123101863,560817778692264,547623101763753,547623101239466,560817241297067,560817240772780,279308974526637,279308974002350,279308972953775,270508584964272,560818852565169,556420268658866,556420268134579,560818315169972,560818314645685,4107749085576597687,3723878398533908715133967536313,290175846307156131593326779,33945864616760112255166,33946116849130403926209,35421892403824187412676,27451673835331179581639,309522645737434884140306632,3367337155829698736959615799497,30506011840789485172599468301488330,311907879299243541086212300,23909610725211147210957,2416152783,6174249168,10469216465,36780085459,38390698197,40538181847,44833149145,4026896605,7248122079,11543089377,37853958371,38390829285,41612054759,45907022057,120960507810026,129756600832235,116561923903724,116561923379437,129757137703150,120959970414831,120959969890544,129756062912753,33650536567599693697267,394124871286943072905269492,33945864629959086248181,191337842970870,200133935993079,186939257491704,472847183614201,481643276636410,481642737668347,226526510551292,235322603573501,222127925072126,516831944216832,503637265715457,516832481087746,2337514919485463383937099796741,2476167837747515523381427867912,2525699946428766109927489310985,110874169610,37635807919851809476876,116241502477,111947714830,102820909328,111947911441,110876397842,461828554846755158853521684,473913975381508598435877141,494455678061052546466844951,2297839181240535331792960917784,22068380863841420033864592079065369,2367220645020199975997378335002,295012731600610359648588060,2436553755900015486631912182046,696982703006230876627884922821027457634595,1911609144309409902263651832101,1911606725867474862646328332584,24989077512599129068293972283920681,696978715322273208257674721511243397075244,85080409585215455019622469322819801392,36750364204313750999346,85080409585223917500413821525277937971,291386101679666085457367349,2535607094701117628934593089846,102823137592,116242747705,113023684922,110874038587,101210362172,2476152119350389037211321176381,30551231273664879989060,113021522245,3723878398533872666537954611528,267197991683150166724317514,3819501137640591692,233350577761484703129801037,3070237586602510439716137668942,101211738448,37783490022612003590483,2535609512110016986025940717911,2535602251470738818255721337176,37783417958417406103899,307095643360032216690594140,28485177916384302305629,3783299521305122794240196153694,8600633083084024076584563507335523,20771653705709708188292620749050216,32616671994013257273705,470277161668759962972721514,67797605706495997883648211980384342382,3070244840157428127491185906031,233350873089307347243700593,2535534551181848309879687385458,3723877189608053071708579172724,309521760077451992008266103,170161387157184808187556202357419348348,111948763517,94768894334,301056475002715806500065664,37783526058004213338498,3783299521305122734857978089859,2535609505025620494823520702852,2535602259293131203978389131653,2535534548968130914852006564230,25151445801896717317554086385226119,2535534550886862543085429068168,83493556617,102820712843,102820974989,3080149578991026791500423827854,299846219936483630902153616,267199467422737639361155474,3723878399419406515654096589203,32616672055589132177814,309522645665377284733538711,1733320387077744279796490441113,302266581756288516842918300,309522645593277903078920607,555392668548685884668290331002590109766049,2476152119350389026202514788778,75729922594317519256485578309858745209281148339661022053994934,23203690671332491853376231406244280,101212262841,25151356598886822673028004585443770,3070237586602492414317411733948,3723878398533908730519077163454,30551285380632888611263,28558900509164714133691707377095104,25151356598886822673028006196384193,24989077542822864908519858592584131,372358007887384040822149573,2535602259293131199580342620614,115170382279,37783526090996810486216,461828554846790351815905738,59818018515166774244110451217749119438,30992789678531565930422283925426639,3783298311641415349487571767760,30992789678531565876414272769593809,30992789678531565930457468298039762,30506011840789780536677421177147860,479948568225676996370371030,250273620792726850219020760,70452816175774495827795735522111001051,479958604479581744309408221,70457359891139638563532955323616924128,115168023009,4248716608564269051576838656482,116242682340,3080141115182015798610119889381,3080135061992547499192057729510,30550546495591060050407,250276129333741468154302955,2535592582130271265268075729393,1911609144309572047242594652658,30506011840789780536712605549761012,28558900509164714169720504127623669,2198814860495936618340010103286,3109912123005168590539379773943,461828407164757958756635132,18256367485954950365224246530675199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 66099135867678880190083869106343406069108979979251071149663011609513669954309224760316212390102746072744793336127006996611668661678165428477391678950904443903207389956051319888507843421492990629340415896825109967924808940139076618990579402184115372568367172524344581667358649097245494194715107272988121224800662085999044934590435372980817804715764998691561645640743474887141696835166914175836551893186458301852322898571340651607170691995976663385784042634640009376827525070818921768456372105416499671410810597815283581994487647724509537498790301128224546231603512875600750650531867620044827023746918544009866341917951986553793352866638594017157982402771092549051469496473867167017622519440863673011789387379547316650143968308973243533907275631421351632581697211290759881074040165133537043213007774435355319377144608379112974570016505657197391042709567793976476047326951475371431202282908869326902322966080876742892615740296689775257087889192318051164908175837700879503621469334863638633859617227103379928447483374982380735761545648600038312176297190658386454151426064152582320295624850373669455102417606561293831425598724834263173845860319352208017347569501866362168563745014301241590839535143518072826335737823908138660032418152828973152648232956651440545680790545831050277427208003833894779202050876148596195107058680671166883052295511910501834299703697475897856430929018168572247095542834309008568871729491874417516500553117007242416777650879856325699505247057630459437324632828155192244394587800207447578111212214547743530339982242153754646235528226994455455400462711320902403338164199606105359082784229075872798627816410436758482353594359651548720882511944488022299423125462342269849322622725176142790447703261825974623842226383266033291971992294121368801749424924181376441612849789757212127129376075240214142195587282075627080267677808907337660617901272848737679628257056056512545729646780302122021964927242576646512898247310973615732184720181864971552370527788506288840137274131710881610164379593749138459480144836531105619338224798371753839808553276945001871174938985794884254960681639192498475105383967175377771875271171496014858252203461456618051168099032787379687925341925383182877432535822513412463248575506074505861916950379780932690052596171376604021691048407837368286532291993365321428780236707538881616544884893473285679789074727341799429032496592249547040046923137633155815034072682787681002479270652874749498381936933955311735539215178405647995935483701013240476169162386175538076932540338842158521239407858985094600394930774449355238532455726752320855717001191952701079709988411034306361557619799381259726743417059297552941174290527271927537060975773017805324297339016483285482140974227574131690252914310799026108307904804912173544878150264701894675238460405945088310561852651778538157125455667935893002579820867760235646993209342473315383941274347218524395145711732460696412008861025311295060964673013216585235694874955240098282660504550981511966556753382444079582768145706322186396455882959122337112765235621272152727640805010264635050416774584440662575353660956620763203697721657461248685867647885526209642720025841462644395552117400116229786500664755314010774510947630218280165848221446272937760816714065862891043576105072401901179197923489995661928802772542796149111318055604988396003122745004066224890093031249714545559175391778844233038373748970233892731460996636285286632396972139424779353327494442683637527939985778019730871407411393918963290953115821634618709999798403331026471297875999884521019442209570456990531344229569165087713788979256322136198177505166549690698993057664082175239276895624862642620112591288465051838313310569637736457155113878410570479433989333383876516531277867096036347491116796079798733291664628554441548162293210718436250707995489286180340530148061764606388182260101063331601859416311967557372929495467544449075190506894594155157183510404991707453119700065184370648241373115008054662742995767260970248712102191084246811611946086100247381345669572169323851598850172738618773225318048941310562239332098293877627549849682044681474957213129156618272301323348327889426637224404457401042266061560619635089833021762155189618195691761515386403470288648041270941207791707316801496739217410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535607095586705433272448356873,30506011848043778176258149627236874,3783299521304960605267365433868,2535607095586705494845100036621,114097164814,3733780710070000138491606798863,3729380746179875344,2535607095586705468456820970001,233350430241601706659713554,1911609144309409902262846525971,195868859424670205243167252,170159196379609149421331482699291726358,3723877189608053071699988222487,101209379352,3733781919733707576651456385564,261155133526676654000935456,3723878398533908688737902826027,268405146651490075718423084,3733780710070000138483015848523,29856974740725743914825768682164888,2535602251470738844645879747286,3070244839271966393151471260377,2535534551182082505856134976227,309522055369566930322854629,3080101211478870072072065389367,25232189124438297957444504305406776,28558900509164714133691705498047369,3783299521305122776637540635532,3783299521305122741453168022414,115169989519,4248750463800889492696113746832,3080135061402197639036995769233,11419108685132514705291805864735783646051832727,28558900509164714133691707108660120,3733773447659456241663342318489,30506011840789780536692826153063322,249905248999747463862172501622948336540,30506011840789780536677421714019230,11419108685132514725114564300384721255110415342,11419108685132514705301479042720563710850896884,11419108685132514705291805865204158007298364405,82763587000727069968587226278508575992672770546513684428788735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6276179969587841009080936835053275784689143228971490914425709267156565512190192717306311365355300059849593245758288251508149426547067066493108648627148496748138506630128939238659140365720250914800456792394723070960180561677521916418730650250172779227130912531628804000544062763846414354803587324764332138897515807306733435832681584158691595918786967725934645331818198497208190348514289871022060616667131994477674212129932032536508114808338015810465762035278818779430745337558426898148620251667305846028499505672219596755510705995182024697604152892580881981171507144214380442723129830746490388250059787300695931656457611790155866015254499326029036557028267149479386722192719141863581416121634870313263986737766226316297079841918228453398968765821604180698267946746120795387400932110081512922958809888697003738526189217572064942547408464396418760242301706703253821536126752808732585896788114780053827208859835662268456873559919787005324239144866571365180390199302134817573509283126389547741723681844312065099149672206609957928963798154669634261591178831980472503317431966254540654047183205403076081351009064364379144469957470138798115015517326145647419979444664149527130561339505017044482580580342991209774152572665549788117539667158257210706183631438411643958277830810466448309350953164162528383409475593655441042934971501340392225931541433275647119586618769426222671032079403034568255556386977267628167222355209934549614933341787194403290677694718371145494933470549742169067920045532311015282861325396763643798932426268977031530285066165129647710295834608090508612388566479037227278688372813368784283378628434069046765401631505479517955273224953791805635824379657846867874437816735317934528623422929606026579295352435072900524591169606737459656624253981279563942633396059039455139375228245176229268080170306753098510069693010229567077135595464979170800526010966436587739968370355175537566455416983083060369733964805228036711378684622307905537582318488267313345229019262597646192302272563680583564333479904113083869938544343661329060489061449204414436308093062812094532213904414668168743401873425743226333761993330422481002783918072476787168498353615534156985045754152811180971913007491334379954306427125167065082795264633943908302331062232531295077846369645382608226629256350550782572579942976731420152373509865183261327154258291019156939876522006289617638730109240085210675150413498660029981860719535720028127925158267226819036039834810088746709310073011951666836403057014872332177680375046733717772576240005751284949644678273062891114082144394102192542990891540181454801334494070111745305643808983617298105596608858983239712885769957648511720075319336310567939488282092844860333202111453467066335443641530063677481664818551292117132215140947706404354122616274906341397716494532597537193669058345127071865206809338536957017503521986482211149820420499614419790387202611185885899042899753667425011763773256501322979765177417271285602310112230758601984568)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1393934165665590173985816145591013710632001,2535607095586705459660727424066,20771653708129330714985940565136451,22717170333585490824875045145941061,374776154674522877107835975,3723878398533818651929728488525,114094019662,109799773263,461828554846790343225611344,309522350535497504375313490,25151356598887265412911167240442963,309522645737434884140307540,3793181271361012626553895588950,116241765463,29856974740725743914863152077509720,30506011840787714231125196656088153,2535607095586795566837647447130,356648170878889568489378909,309522350535497500080346206,305895129976429694563030112,2535534550886718419098844042337,34831632655246777521251,2387028895017181412211581785188,3050424501049698372594478257254,111949288551,374784861591768861665694825,3624823851101936661010415195242,2347400303698572666690706478188,84413117695186279659306161701256828013,10385851611652834860714722671236212,3733733552221550857218802979957,3783299521305122770042350179448,32470161148251430589562,454574999821002989960434815,275668146031837441188992129,3723878398533872701733869458562,23909826915584906826884,4576057476125529222,127895220419994674564521869248765150071068923040903,33649779844097590301833,35420667275173707650187,36601258895891119215757,26861378024972473799823,23909718829193849738385,34684040540910610683027,33059484033738884519061,37192743608169986167958,23909772878986988360855,32321614270791040504985,3783299521305050712447506158746,523482737404368250154554524,270826244791502937268196510,256314707179050564649096351,307094610216265481500693666,224887063195659512342090915,37191554706249824998565,34240472037204135482535,102822352041,3793203037191682791817545258154,37486702611429177889964,696978715322154376894088127588318923494574,10385851581424081578169382155883699,33060384698677232178357,30507259758095331026126583596061878,6277847115115664653299395338584832699523051061949070972087,6277862078334847772246122606775239188053779574218267432121,6277820169044021992850682609272639816224695071916084827322,6277862084181568032528373191290760354779947454575165183163,6277820180006622480879902455239236713513207879677292975292,766338759927525437819700036592246218425524713363477693,766340952179981434174077342119495292850054197262292158,766331816322898932927817441747933410086389488289191103,6277820174524876162076278207640280864615301727340857791680,6277862078700446210822862587400477732899914170498939229378,6277772278558369933823858910928041369062706986318516589763,51428123608937181843806092961094474735855565110062574380389572,766335836299906133705196471475396470137395995410306247,253900693057175954452616392,6277847115115664762194405375917702143570626282480211465418,32174472690159508329675,34535655966782998516940,33945288098829181195469,27451890065298370401487,34535655962384952005840,31584104809011551474897,29517529023204852634834,30108185121534821668051,309522645737445879256585428,36159672105764133967063,36750112020318482076888,360275537912893099765470425,340930363327552033328272602,336094069753274360757032155,319167042423477278177629404,319162319768746440194659549,355439244338615427194229982,423142632894712303955416287,2535607094701117628935935268064,454574999821002981101966561,374785746963422407639733474,3070244848864345375677988148451,3723878398533908715125376586980,3723878398533872686328894493925,3723878398533908730530352501990,67796956609947007405797159546214552807,493256788495342665231176938,493257378863210619048629483,4159609109565641063085958894828,4278463442890525758129441543405,4090253029095270880087980479727,4090301394983969988251246466289,4209121874843481996410426234099,4209126711137056274081923863797,115168220406,4248752881947676631531862562040,4129867110352403048884752454906,4129915477421837873158001595644,105504937213,475112864947218479671547135,475123491568991181428036865,475121130313705348586345731,106578547972,107654583557,484794898125908214825686279,489630601404366731524510985,109799249163,109798790412,766333278002964003490463570626713528903774038134232333,766333278002964003490463570626713528759658850058376462,766333278002964003490463570626713528507457270925628687,766333278002964003490463570626714414383518373211673872,766333278002964003490463570626713528345171551272146193,766333278002964003490463570626713528651572459001484562,766333278002964003490463570626713528687601256020448531,766333278002964003490463570629133151466463169619563796,766333278002964003490463570626713528345228728293790997,6277802213400281116593877570623569337756115412121539712279,6277802217054659690681042924248943015708542572191261529368,6277802213400637988411403261262032505298563207528986318105,6277862082353977220460926924485218323735488290245697738010,766333278002964003490463570626713528345182548805424412,6277802215593158053350140006045258182992259543739235964189,6277820178179031668812456188433694682468712660162527499550,6277844123421857698325868037605993906049706720553497662751,766339855474032069468087641869158144267602977858393376,766333278002964003490463570630342077286077798794269985,30255578934535570724130,34682797512225863111971,93544713889625717408128726800660068883567979402534,93544713889625717002371594793325265942136862676265,93544713889625717408128725589815787885273011328300,51428148119888562336933666785999942966757469436593052283442480,454574852247070182097589554,3723869934872273547237672064308,6277679482337803280444543545877208959324051653974816068920,291385954105665107338073401,2416750342639167902335458448702,3070237586602510439716138194239,285340734711818994744169792,6277736354847321415385708005383123681640538796349789181250,421293763937859957367474459095188039802771681874789049513763280195,30506962616218127946426125511300421,2476148492572930182314990343494,51427657598579671689948825472542144517739402295813263993476423,34240327906621554660681,3451258262443348087559089653260611339488447511929031728158787303380298,3486308759976618438091416278347,249913038346299138246847887147439756622,421296175056100065825070868359914298114321422586278640094157346128,26861594155954623845714,99064255827,3109912127876189896508756792660,2047287610133179675142859125244639843718489,2416739461273719753907621893468,696978715322273227600782983254887592301918,27156778182317086840160,268409573888093161519682914,63810651965122397204138449283530167658,1049896470536797712518548264302,2179039251643550627919248627055,222468326869541567297983860,19798018798437139996771891847501174,766318296183813875678162573780173111388679713886442871,13827670812407430321789372811158974516642256248,3723878398533314149815147074937,2238410805652363463629657445754,268409573888093162857796987,2179001772729533281170834888060,268409573888093128766494077,34978377824552296486270,6277847115116021595895653348828028376718963531897472685440,411048357058066173695497602,28272599862605690746377148758477981138873664483538517101256701234277389700,2228558066273847025726294824325,2535573240645593299669373326727,277153449070441320806481346283101099404,277153854956322717085961296525457659278,85080409565402373451361176314947868056,2535573237251068093547833759129,2535592580064181894622837904794,2179022327420179975438831588764,2228539928991595186434796557725,85080896402689045958799755536240186783,1743228743095269751715900167584,421297581519261535007586901104094473221670751439902265268770313635,85080896402689043596913945956034844070,2387020430027524740010880538023,291384330143556117121471913,2535534551182082505855598106028,2535534551182082510253644617133,6277820171967248296742545234851486500495962470476175250862,2535592584786602458074896569775,304682365432396758633715120,2228558062140731386156382819761,1393956765381442145305264538322552485975475,2387020430027524740010880669109,80427868072397680304756257846635304377,277153449228916991009307096971806905789,82955769278,37783490024808610928064,10304672454428764718536550725424577,10304672454427731070294098092791234,80426732138609165279380033112810231241,658865095573719212305854200108931993081293,309522350535433726526887374,421299991828215283072571308533180293893941749647357061629465269711,2337458098201018016701543388624,3451289533458694801331969211369211831215618385785165165485501476902354,307100218566825491315856852,3109858921414632362678089487829,2337514919485481402737951380950,421296576692489507762924783374333599524804543645007522536833291736,421296576766091197899433000224004992879543025725446575299518404059,3724005335744968292979558847964,309522645611320897482626526,309518217924197287228904928,766332913118225510311115078973445291390169791497377250,51427657673417325155595806857819627899198141284649922085656035,51427657673417325735453298297333607248170482030382044593657316,2535609513438380746313332135397,275661947511497510402856422,6277772283674250047231300264311233449531916360290542163431,51427927431550479901531024568870296144958191389033765423945192,696982703006230876627884922818824138954217,6277811195058816379226024415328261087250610113191347623402,295012731672674566862411243,29856974723800044570495395249559020,295010370201160965587342829,309522645467177112707241454,421292960738577996614064352264854787916327434195223424344173975023,36455018197933184128497,766333277378483243582405404935426537572909176503801330,51427927407601217946085968112550387181077132104550507647210995,34831632655242214118901,35126023839124121130488,24989077512599129068293971209983481,2535573241531235197771433547258,309518217906306051203831292,29517727199182522193405,309522645467163914541176319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 294861319154640752513516077262267817876830143885737098069252960662854220531541039312027474371041520223188099272333102435847262392919304971568691818616648383225377973523606152665628660424418482471814113050749006370386548272510186303468690742041962809423339471653565434471168306511952047990403415338944008207648911127349320347370977079067610785445792450275787297750614633705377861803679064534498652828256822996882068074412709353615194414778607807540863745926903060429116931768498947595537953522690566680145624495524488594501579701615250557220323685169702678553652006875570872134719772304124379857820027007741460990178638659140168208491559503157620979513350786351340634551504253403725395890097361651462105436130790624535809803108191035703544997899305788219002468217284316597565155058434601197593055934585217073974922762053863648388890420578356660599623337939126696107161224981130283519839351750107731680708057883249791322862202438755075994651914547008282231837894322430027680402440431484906625848564010136997567170300363744372593725952164690665516639420597362386927551692841837685800613942376943709257272515096628134946062996195367932919836961532485579433331076570743807405609049334840746302020845551332552603950969780318770686628083971615377569398719915771883622349198012067834813946693876842770230354428527298344246905969249661300606512511696483473944567123716458113883877299817144448550380772796003593951720782182203541716106856862697174135546325512891343256755978344072232150728629019313169579291843888986404012062912121046777522233531789290784221391127573653038178059661846191883188423116744573613668629472509984448144357322539661706552784663067722520240892068347059454412426027567834384883009250861497013022673337253854961515536591988327611009167236297903843258605036648934231074947205890268415843069038205988329123564981940802465573087167031759116221826977207506802720557274032534365818980833760375969910514480236021639743594808461663151395633983513881768634876495489028137345524216329220263571131193062943382999208788109651416167984226897536340730466058854264950253964997343970789365811694165173962858814705742460459545389143697629749659788122219949375048046538847208708580351316493547972605856575603583600301385182557877178514797968414331118020381368645232213473790210691387887900995689131650560239418794411135039177150444672658322611163641964145421348715145015878364369304074315576980289678078311155308516902626425200956595676380831632510126330761792301852321643147368885727426656099158838505542596475930287587361612024658451902160733318895099577731118042691134289916123341270853795962824138017383524920060132487055491841849785615053227554107836905710277773427219388106000614672843556922232647668290285099656105176735194493682148478508322297301874882328093525955413643023446064680170122077614619488928596283423089322434238672746351910881011342722593262833604256731651632660348590140927514315140128544277257233180624687878569122549191897637645996023591027076646960581533608385102379657316646789580228925118247532225287887391755270594308236395927580179004712406867282162818790754916669702544965492522240708921870510506110160297499740941033852701060375930423278994313098060332133391869565668922733350722544723438810281759238581883649832464292915994449514883865113230463239350869983435273168908750644154200838370426729736907838835556104593391458046708770863237174285024985651063164100798061952859675450509921240860013481040849306833783548039158563472193961167041607236335575392460228066860893516827017968592402054299379952821294388157860872856803349201779434521861277726250309447762616306009076605631246167362076178839472908108767843378549284801340403038988949766356629660761368681001677763071689536696068564026723615587682892576584840170413622393761351149949229582999994545731953828353864397964010442092618094574882252297376475285927859098474894105755405201889879496712652660)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522645683378491520423424,3451292826677520933017242353178750173692436310105233248786513741092356,1862070986719092325309359887878,3451261559077653250955206699441650532273005577760014512457375490119175,766329623847419151034521699759080911134363649551242761,33101942368427631102561061720888842,2535573237251032055952574289419,30587141469531504705757496295855628,285340734711810198651147794,461828554846816746537981460,272038565550731833475995160,3050424501049752422387882268185,6277823172795708175649018825738846294042593794282799633947,2535573237250959980765545141789,2535573237251068067156602033695,2693894148418124077380078540322,2535534550296422617535426106916,2535534549115776944826393335333,34093618750726335108653,2535573237251068093545686472240,51428123608940468795204281832215023038518437263396169204504115,461828407020607583086941748,6277847120231277195880732204656031286521578130605251892793,4050661917871631396599383660091,3050424501049698372587767830076,18243686561005654557808087485114705637470836289,37193104124839399691842,555407955725550533873889756378362844354116,3070244848864273304883368334917,2535592580064145890017490769478,6277790243337075786541413549046016002622836435732043011655,23909772878987793733194,5620305079047159135321445132250311042361595471,696982703330798934589699265315005591983698,374785156793719442013099604,421299991877282080239470028917181619940709620370851401978625791573,51428221658717685921884845461978517364979357551340399117669976,766338759882994726154958345509575163798573798139500125,309521760167585557207357022,6277847121327403423878909393308794911058790395347201300065,85080409446566169586263853060223276644,309513494747086293048268389,1393961417436008766705761641601685162563177,85080896402679367025142574303210149485,309522645683402684265076334,309522350535497504375314085,20771713137714582828477245588117210,93544713889625717164739810347618912161204360582913,3070233959825051595825124316930,6277679482337803253217301488548885563332237347878925113092,84416039025770355487874760434180757256,2387032521352044518912463148809,2535609513438380717724418381578,3050387024349290319090063021835,3050387024349290319090063152909,301058097577522590191425294,10304612959555172107361790160672527,2535592584787088910602568505106,421296174957990419656121422752484851201865624021200040326702962452,6277847120962875442863727665049214959174906152094124087063,6277847120229849910075071759246043075782094669974227785500,766338759793682850350798520073988243132759820975085341,6277865080991121192996963740581203001397863948935161583392,51428246235520676349786707033308325244963542988025767864440610,2535573241236087292592080787235,51428123614927877055225464022811378865159609207632241874048806,766338759303180795511032878845061902703435307275392808,766338759927705106909434292100954880218248686979127081,6277847121327002010465335842092247268129882724840093652778,309522350373304133230171947,285334240503053958726719278,30992779768966032055331598674663217,2377054044537694143155753457458,4413800345921787703,3351078359224915769,1198400919546586452236937336638,421300393955090108362923619508905984469957893674264966785142232896,766329257758353300195965215187210767204087858573219649,170161387176995477069626962895728023365,3070166259093691409269766526790,295010370201167567222085447,36601619197035313534796,1383072382911503078022919356420435092346708,3723878398533872664338930374492,67797524626382444011397843746247808862,51428246235519579866746785679629702216767513413387241819346783,3070196483124643542324197758817,309522350535486509255923570,27585225986602111447124855753578356,30507259758094297918360070739728264,6277862073949227670539675699543268474639026005197599414153,30994017771870788473401489227618188,233348806874079994353948557,455782891505949016371009422,1911606725867474862646596966288,247857539806734889492551571,3882326258719940343936451811221,5709682301696517132684382637595283649372755867,35422018535405181605789,6277799224630012708612099548308119111822631915790934611871,6277865078067716700928880322050402994404986339051001223073,37635411574486292731810,766340220983305772386174987303561297231805474045040547,309522645467177113512548260,6277679482337803253217301488459747835874591894940314638245,442483380261466868974720934,2535607094257621028876032186281,454574999820961199659194282,309513495017311066246387627,302264220284781502705276844,2535609513289851920638067120045,2535609513881102575493447620526,2535607091896437796240523827121,6277847115846237066003258715089579931134185510961310734258,291384329711228145885452213,6277847119134615749997790281047870804745822305187158955962,302264662988605082016061371,305891440501511969968035772,51428246187625805122243800371994450855410153406997967314229181,3050430545678742395942117087166,3783298311641415384663353431999,51427755753133768386160706417743930953289209596327614966273984,3050424504739029172934121658305,4090256657200985375872209491908,10304335654941447557899518831368133,10385792154261403704605976006793158,33832257685097987925525783196243911,10385792168770284481460194453002185,7789386226204146541703005213366218,33831970449157917228006705197619147,33832128924828120053757393903425485,10304672454430092956103678298134478,15091123008167146522075523541243855,10385792185695245956060604315506641,85080409565416877166995646704291878866,80427868112026271033429461185101338579,80427462463830570631743914838069909460,77102688553871819059429653044181702617,59819560017913150879960194246011721692,128617809089700860333219428829049656055407378110433,1017711189074136231503312633237279306549221937459173350,9244375313765968602896380110397918853172734368122965006311,2476152119350389041610709866472,168832077120498566089486490802651797485,6277859090295240887387545495990774146923509045863785043951,2535607095586705494857716996080,279289906552890390252820465,3109858921414614328486222698483,421299187868698786740013568474130145948335628692651689448039651317,3070244840157428127491186431990,3109858921414632362679431141367,253902993706008952314097032741160687608,766340221607590508382346165471026336990707684075771898,2228552021201900888468440913916,51428221703620860978359662648830493345320926983976738195118077,1862074615858022673997233526783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 179781501397905421294785018727411719535810236181355353249751440981405567187441860450569702682842601914797805772776690860677760565848638998095578814259193730958916919941397941742991808601532190668022751512996896590228597018132547743005585025269329706138545081931159534640378197808730200838444684451607358243472439297916783401337597887565481181049127439638949970710355817250387583848400972752652203759994038053596727990270779913230696459403060039561547183616404840295038540428107065659746746698523896002803559972364892897618490835854729797225108390206268174275147244947245936048125698633334925506006510764356223121526110168624309224378032287310343863464339765462194489307940271830974407021446181343800553914842147882738305005349467045127913314409386424657674119904466650397692413378872510031915514292301835114146640239886156981688617872907398759252540439842993987147556423600748332793511243812738229645852266361362075413649357192119454250266062505635317821248844423824493904239640455827823595335615631762230342027182864817375692139256456268897016445571717072812307879986952109500532710774357565905242763205686829355133602059960458854525013558142590592975875726805551101140646479343875977704058216044530555237535373861185386236355874596573455357140157926030667922064488204017576532762980744527576408181514386313135595664662507244194027753974731094269925849376871503780188214984272770621827686922804429154351035121957101506165128800598863515698667448244012905567261935576526104200634684715388600132226593884288370066805321240080557270436491436126513007244575824287898754045943428309362172477678680038823854495565270174671456306246543289998510940993892785590251203829464957289805145763086091843554790907043356421912004942793568526765308000274519248952225438144085072334512339146681674638812830413194207762446422392362862813692673190171072324749658199770575483424382265342089584355627177591054856079429286718239306844380740436250622818954836583071644954362115259972986979082542711469035398829774139785479294371017345169187695499690437957574440293326373996795087820608159309911765960972005480968044009899816271624296810750185919364854737223698817499777041637749758721665616485288385260460074596375892479071890403923404769016466537491438611839677492774810794646246428877453999900063077887353066170375876886764425870476205304031831004900810384916784926713242810725097484777373068916673157512827108490087167654407613774472092790600398758968366515549055638182810404477893516873513282055965371083374026883922806626823017168263417968442701635624349188350114550745624979347370772851585424581890405793091683967489975290068754720453973289893995416464770528529903254828273397596506054441665432005972132591169550502238262672390174225759100767429238334876112083010233798128647477376639929430108094746907095228841961299118257258504853107919645110177784619628510647767651095253136622706170194380150197344777900090250523657148002357057196340833786428155462574627752972508267970966288429528639863836509275524594862934272499084441965955348077434633870143517717435327348937999762850724859495702638412469880442904776839316233419414313476508264228125523529466840133791219293690279331441864946983216550464185069945834241961485274203197681550637634710982225836548868148459027522989568448890290088865496929627373128785477817172386997502391103132373947364340009732628745735374762943420968342672764997094845703224013805052339394578316172041067649436110523705208980320397802179839619478626092364794480256030425004376000371855929437572183353961221597775150468978405872785302)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [305894244640800547561445377,19797890041790804217986280237176836,146232362179772023634540092992006526984,6277679482337803253217301650827980313506543355517893744649,210375526448060995361052683,2505892903733876423708277282829,6277757306934794191211273169361670223543360346010491951119,421296577084850274418890403766204271217140945275213370905421289489,2337464144601003531920529037331,372367009952535204732901397,374785747035486605189781527,10385851610443466391306522017339419,461828554846755158048348189,2535607095586795531661597349918,6277859089198757820243602463692672502372348116556943071264,3783299521305050719057461844003,2535609505025620470633995999279,2535602251470702789458702374960,1842265156787323341012868405297,37783489987422799665204,307102578669209612637182006,2505855422014873001692840204343,5149866564130279539921698941680989568772739102561544227268749876795461,3783298310312817347042902775881,93547211720097247075427232092135120378803965532238,3451268139488306865611560222678444510297802117827347255714998069368913,309522645611292308568741970,309518217924302857793673299,10385792183276066169276841876658262,379621450331966117467986007,2505885649293406934004113479768,2535592586705766480247299545178,2535609513880958484486842882139,18199259295180862886298241711057086235334219870,305892916078840100493891680,2337458098201018027696659273826,696978715322243524299593896481140519770213,309522350283243135798515814,309522645737445878182713448,309522645737434879845341289,37488252056408373106798,6277859090294750134875578431313342428961230321543630166128,170161711715346499404511476355532068977,307102579966246305322244211,6277859089198757771242941627077530135097463834695215487093,256317952580916271517440118,6277679482337803264110989933672173595923348494257619343479,696978715322273227605948756215245447370872,418007978647011427865684026393596918589211867482779385282102433944,2047307549526969251736977843374402010093721,32322569069099636365466,2387033729982662174168150743196,28272923426401551632179843925152144861386444469890652995637221873497282721,28558900518836120726630953609336994,249913038346299138246847882733287086243,204721233600970220444824428248038512806,3050483746679000834445918476455,34481364113432920647118142201960617,6277802213399790462085225615581321519907675513898373879978,5709682301696517132684382194459074923416295596,307103760629918017554520238,290175846847588086878771375,290175847388020042164213937,3451245100415733733688616791806394181991414121525697888314990370625714,114741705684016548300411384215042643276104031049913,116070898748993955215153339,150905753736704127701821282953430936052896224909506,309521760077484977357625539,3451261551242800319471793375490441027313079071028272488572130495436998,309521760077484977357625543,2535592584787088904016773519560,2535573237250959974167401633993,6277859081524625235515950109591104586836185374047625156813,473913974660849086315436238,1822452069906255648387078723792,2535607095586705433268421826769,10304335691209517672548142758533346,696982703330798950301011905231397888137492,93547211801765015136452463323344845965666683328819,83492837694,2535607095586705494845100038463,421300393955117050413429612228446421797032849505371794553238329670,10385792160302638583755159471167818,421296576079443398373021635945334853946350546193558018053723527500,2535534551182082505858819594574,421299992196014212514518581589500823514531262105964767262651291987,51428221703615014971821229402127184050325719826197578739194201,309522350535453511024810330,28272963854794382233050127720385016309973896734828552996146349378960234853,2535534551182082512453205137809,766340586492323553720753932651426952326901768080693705,28484673513222278846922,421300394028676834913490629209708257078123514732709743456625727952,421297379548465527868159406926381024260230150043745937081950902783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6897694458413709911859785962539245325440638564196172052895779303503213129801621435962064187176129759035113032794452388586196484355045509167432164647971274315603376431133710633995362800821320575093214463924363782399189432035277536653806837218475339529061450473975114962102520537566616947932837691388421830593697614095676072918793505400334828509231580388236857166734955568315371966841115357432094199191427243904585645649305129735521471721495785897508542572179201513598425951521531872332301290377217364002084915420106848804383285697580897214374571833662401733450742199487279929004083801847587759338926974549827628403938791908754147049352774518098633846122910182204458377859054943385721096589827235198044800786014513278444254898889124227758544979564788805437206944455874059466012868635222752800670083808614923029220921453661949971147177466957796467901524420274963207259159298919100631149670647203444207561511907647053696948807982177718188120841845062137547941197095059911986922985898012461180881812123145362839355339444676197320245398828920200749966466890461499285344698131772792410304513557657959916366416040024578584801704548939005087295769255219702122742435057880757765108504123246821812121275299089989715468145841971630364939769213291989435744118410295572859584358057030772604625295971037310654660225199343206697387241146707927060336051050308122402295880025761076657130603382687151838048068311678558499674165091821712059090703645202858848920658880815406940453276984600673400298786145825983924520059337337715458019624373098859770982377638676461697779448507694532389545410668496988764989643500563108521757356757442700026776288825428510745395762087209251043035571484328119328690612974740140429045659979924478903518862276366691446052353280882686538217274246262080196914821046956271247493542644370231274053904562503119004110666474917546861212281618544664627477147521316097139943955775692906777850083719885815260398283960529059447688980327139899252222049158686997262975094539587906963937239429144637270571302091988421754188463818838689330708971716171908419512976139987846820673824369769645351171444566198179030948888108744695914976872636753787475117021426767149747696824314568918657703372460855278986788023679858587240995240852678746841107384676381310431481500492123460923849235723695563582528001001882053000048205545819343652635630650945837232521116981520063490764376547205180413258143781864536201106237920888910931350428079742671598191280683846442793949274892174343290597807391054839454388671030303183336478410145070441470416900910273878355346021863258135766323349839094414835143885876356597549786068521528297937204928123889442432953649299546350793349663528011764330964324573265302733203019956634050787936721337988304280530635120831665315875003192055840040878177741076364255020158457889054295785069587335299131771162311285617781498545657838959173907449167791776274238631983382199516185021159680780714585909783512928388370491974773700520882939422711210948711256670947364827222721332546959964975060841582611507251412947348776722394006225562116703922833716339134200219508124119452284391800467234641094223408325438138477700263787576990849369977791564177225870731567404683062)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309521760077504764539869783,305895130102515090966092467,309522350535444721643166388,2535607087174017274570175191733,20771574454571847300544948117347003,309522350283243142510418620,309522350427345129734838974,421300394028676836374992277429647079100247690319071272418051234495,28558900526089675518206931089726145,2228539928253725423486414691014,6277859095046013363744832394282672464781264339523696204493,6277859091757099336641624904164727179680536743064473311951,309522350283199155333405392,309522349724715414117587665,28272923426401551852883156187274421640223575945160192903816905477447883475,2337458098053444077306006510293,291384329783294536016403160,766340220849457728436107473920873953307494923629894361,3367314186239072009213235206874,51428221535984065057952585779529364330172326118845460918213341,2179001772729515266772325407454,766339855474070192391620751148850961905995348281006816,2505855422015125207673240853217,2535607095586795531653274835682,309522350283243135798516451,766340221607530614033145487368909972622312033131829988,17850679645947489401656219202362087,33059844266730003110632,3644784427818549212905823804137,3723878398533872686337485445867,421287938615798040578694260888376046309583254759600993137426832108,10304583310648117730904779124873966,374793864827864733374978800,45749042318667342387954,19148912316906225125729595191335669,139588571568818932842907852239720156177231732579063,295010370147117773816503033,3451269787002051735478532240112554750497687819329271515258821629319930,6277859089930088349389205681702950363766325806271393307389,168832483600661306745518677467543149315,3451289533458694789356424795079793319454654581905326099772852879629061,3451222059133375558692101806755365923071307694435481313925584486800136,6277859094314593413833067439487369040317436535107646528266,6277859089930088349389205681732665762183935359185252129550,309522350283243131771984655,1109328481019049873395005070099,1257893375287558382342231792405,2535609505025620477231066159895,30505942506474107692912768907483928,51427755738157394261134311443098151905064956809330997398477595,421299991877282078777968391586278701766740185038565730385353120541,20771693327045701027888691837279009,3783299521305104727055732284195,51428270755450792017720086849816748716127361920179875333151524,2535607094701207722917373582117,6277859094680057873695434288387207611384945766513056815925,3451190793140617548420663385175820434743522152367846237098441059736374,3451190793140617548420663385175815117344592822371371720006671492324151,187506402908059536664312819931651712706716194911628172655355871641829066812194433127357240,9637098279260892955230969453369126455334179886632385256249,9539018564645476068296035243631506667582580582812634716986,9833257708491726729100837872844430110695012649833644563259,10029417137722560502970706292319605606340577101911387413308,9735177993876309842165903663106746243085779190452135795517,28272154977407938956662074451360402673839779418975946796387683483693849406,10029417137722560502970706292319663636108264363188618992447,5513815960262711088781672566132631406126694077629346813440518359554881,28272154977407938956662075183092421464240565378262569986442165587405839171,51426750319311284250328891263903612081954620500123317720980292,2608795791831834176338140125998614237391268933109072774003594687223327729081588549,3451190793140617548420663385197609141024122833844034126843531619408710,2519867467297575338252837609502955515476775569304958864691246852426899065304980295,3451190793140617548420663385175819770535231896075747810357481977289544,187506402908059536664312819932455328896314310744090359904053666662046325393513214006991712,369124833395262706720253708207746878552816389234487918381696671516599769504609,1862070986719092312114951920482,20771693310112769424868760750988131,3451289536471752662192031538959441515117694193816725919874535038262116,30993898990080244087441463403453286,421296174344926345852664726472721253362405491143616019991993260903,28272154977407938956662074451360321001417391919932209241478112669132331881,2337458097758224101338476223338,2476177510334664025948669975403,2337514919485463383940321647468,421300394028652888210590237282018355861749916077789261565483424621,231605493574925835932975713905178329632798786533798613676841146997180740639598,5709655077114132859360162775944337373491862387,573444380959072034556758101426276632279598563976811744288210576248897464400103810139216421027644395887493,309513494711057495492434822,3451292827882601731858686560408571735084647613513729027264266246691825,2582563900855975156710861764478022291005279002983221429316618112598540738206042007005632271065191849240450968144244513791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 236567725966314987596587406021525373487578102944582340654435349833755165707704961900341677826192241999274979571935317172422518315478670951808763171659779648643670985843100927114122592211973383077732169364752103946155447368641707205590018842907044292650449336887889819479491915200995993069499922014004303824134066603181801397460634045441556182959070005226251600357276354466581320279672663501027205405514141069714278920033658590768109597495405980530541994494646200291247232988566064803067838331974712215008422688978424047809510116518036080985264929961547835428781970079589854507503016595855557489669553541546008349363205878977025756186769502367911380329346324356214884661877900460308308361219956039889323939419482629666318637522302594383575636351649445002973019637117789628540549726306307652233527705608235111879949391836637279365524072642017863028742365961091153633830868345634317714333745678860079097314962242751913559578137980276792228911415231987923438661451092427205497582307828106860888620577663735186722795114283337204485620143674083101269379359617477209285445734680081748960843403438897134102916135778977803060677619278142961703937833447626248679511602098296669970663037383163960244853036083979093017642755120004333240158469233935854834062137169752142020767326461639769708001973342088743097659591256634465454281748313515005819116269671358129639611592697558501349054054450182794878770644299206041620941864220096676232067002199411191077467104016217877661449794676925103327392996235645543558701883309679504576352533745746033426959907084427153117978640817092753942519732249389026070833735505860035363529693880177007778104816005710443736023473562356561797560213341183354231834652447960502662512507439401878874978283809327100117927196222034491516959183373138403936253122908215645845391246068032022497386974477856873384734522192340707513091634800615645844318042279961377657706414031559839330422580744891452695721545985273226536169455246556076251946435116187777712951276415961412821772093708068896464929862535653179238206736548290050193516330690958633252966353582771715946013983079298817285692728097766630781495246074182386599638346731294829677416503243042923081013274599978868404658422118180855154494711592994965856206609716709316683460498794953547524329678726348276761374986751500053263994774173726591659709950372534595621437727591539234702562026990211067588216323126806997690412742869807066378139418406849292432041899250439548877319753906270876714124198194432882421959461528487045233199352839955326066539764155768350886338548890356643126500875391299522294330844454101965503403784541885862759484043925619446077294952248502818793209736610280727919799325221833920197223169510115760235785296792470027343200986022499832424920666317938449084878066979163878072238489315006908652545837868015984221352710572988568167344297410418227326385288969172986606404799670776695779025239412016814618390757254257221826563713257271811886832237265899187597879126527369625603916377685719869986558868341218042376879830030466114391998728057477387647388413274354276626575517488892033787477897339432300073825344858181534420172880129389368071421658955883861382672612700704379392878229163927286841837)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30505942512520507732433790361705600,6277865082452266018406019721457726946181806140280144272576,3090490883059069549300195423625773544685598677967205059360241306013073319785602247,3090490883059069549300195423625773544507192716378960074227955559831886427737758926,3451289533457689373497624487883246602069777792854432836341555485088997,51428221664699610874611277399117668009589252168219970646711526,421296375212181878226627624188208300396781867838583419829191318759,28272963882776598127517011888764748464627422873386231213975368354338577641,3451261559479142529801032841647861327651738957230133790173071811157227,28272734627781020217112931332106912210096965334259715843785834165213469932,2436557382677474330519436303600,51428221595849729929346663297770348586029437023613729929305329,2228553225847157128277437029619,2079965352155032487028647259807208720669965,12583341715262671062015408712424882494764200958310714262850701534867320167394181727549369491987726,2515719046891646965199987907855,12583341691886293396368683651068351519346882397755472366199920169438058531686030087603200493493531,37488107906035925949725,28272734627781020217112931332062310719699822958338229800558841653196365086,51428221679673792167351407833434276097992512423478721200397602,3723877189608089100496201882964,3451289534262212767525743052714522872951871105577370682479840207445500,231612119345785152839159482773745279804913958812732346966844609462858632830463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 438186866781065219513610057859832879651373944660586331755577510774610152950857832819435834881852840444614215610161913603260612253712233923597610372986577977095306070351879071089391269613169121677880167319585134567037339089580316265071330137721586525407301360893412728952725803926827430652793006738039503479373535187787037168866152871876649122260634357538019655708630259541752610424080221597207216075989644324338930032369865375971369760050675597940788618468740889195153140352960223458202030703545014768300869157683180451271280009191717690745958527336023684853604794799791917567829552482656642660579906083651506566860495834976750517947612921847043808288135955718546220590485201039735339562087233514941557030848058675589214274666199058023292814222345949227903894445999856129504438901208044348433627293870609280302237527879650455729176900132376144051084556283545100642292369161199034248770297863538946629257179649702453310314205748007503160007142393612053837142961378748179422728184493397443444926402246908322131497400677672024618551933957807708809688175401037463211970959964648318237441790371625234017437831357763346671774175490303811517656270883210818168051704324186638073789901128513213016232925280530593952896246965305162426050764710888248191239473947507030400055421494700282115500650927963141897610168506698989131300891036042464552227934410868249192929470623235666902390144754733048812129027321374355223716642291802748228404622000289883972600883549733507184481145842040739095967404066742192293068204381752212803618267980951606539604019193274783756979356864842127281609964690345482020140755710004983313310182754771259933981017792640024210933577796228675788310592090531549358830752650705885926731880350026660581782574609293749128825343153634438934209208787224069214724135357609972711154406595005871640015425948699606237810553008086763003109263197105472265423650847864603292636248414873986416056377343399583151380153805262179046994947757431388828438561218569742264537392480859841154113721206853599174580418065141972662865353825603853677109947476355593827556504120357046353719552920680740223827130160387224837757135399228093841899125060377916492498395822210144829054357659579509042815627951055409922464216190227855435818102909804587767048428605345691317228766909836959612652311324264738179851769536397235140886941554576728942431594202047418862045608187452942938403170074958998685928463704849676911571006338526250507720035413448967454080434762906455180402181567487858712634915095154874433956968920334734886119568657218925754302473394591724362106115567897365331927336066078480398159281020419556267216231146511758662092535136270132652644047159947299071918560762311602561431161579500831617467592863389405998974813387076024230279092688125026035772590391040348634929201673240728588457120153873141583607934488897033093496292610605993396910319176019480)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [42187706893355852960607089141452897955673869075030563040100477160314379789,2535534550886862549679277121200,372361697218184384223158046,642511599809138600658772494793726065516322,31732093114755835895656,6277859089928259661060336816999596837472741767797076795390,1822439979614915722181572042751]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 43936228482252894841550862672017514198704168147261713244133406674648020361665645132740871623387827704866685343999044649122076072013643180934784033063539772174772262159365048735815050025657832568922858778656122590458877278485718285928103670715829993566064666343876584646538899565104353115118176552286385479588606664756828163736704301419533076620249768713341259276324760863930958647125998515292022285103996045568613883113451914816968978654639548021037205812456121301667665346717518104772807892947970517268132534773386122696886609644211705287088272282699537288972090614657946228467790501239857633555001422155057174371870041187555790956198320804874148514492276266087644801388644124618968915050349486900382111719070455741147842927621157969598670861219208656370726835051419728259322867324642296902446724134201964544745051781960503701700392020737738757926584367962443516592274447493518433425370456790482546497987591462696286589362833443614589834171772835024416916238748802403846776813439327385998809673218763230062934847819561055490939609566690586452562156855114492074607916694577458246874273570047184707971502920091200160438905553412376946328366774780820707913796877238244882654759884044132717175211837406497079647895011740922866596017861822300751102153661932310397567352204703394117318937666821593173688164282248170398770229621049890101638322641461069921383026566476234969100133669851746285542125164315131335745648877394349817825132879096813286759418691845987010719219974246172207545900489186831154894575509750169634509472127368864538043815024672476214811121257875897215333183713600858285549774724702718159200800115200240723792860544098609317828282115644464952708763629388684908758482207308602548518781258097372616892933902067190280282542229284492756235973241065070989628926669213447193534799461551063108842781948940318444019769110084124121887289654434381245622256981317083496793985684052407270238838869332703366127005211645243058921192038793913634775865983036105204240408422795698981552160722529024180181502703219826760370771820601528102151029980689118737590223590711182031651964795970741287175555565299561912294872638241302348688825591653776813485731151720262030321841348593277607452898460906204343512726644235179679998765964803981452307243699288308546255661892465901271518068765732718627851350252504026259396327150264956117477861527871974448314523452061570579161795221102314277010379745946508391255749249207202151011803300464748944759792553333437618539607447015162011464147124113668216322202496891911644994600730682099886404349642287860396244413803861725429806535740826807818606562001325373789417399496174009477186579892257958185377705521002260646286263174439586077344900044358170489377787100233364739095433799193943775495699657990028359732710129212337003711987416955240690324938147281218066786654068147101)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421287938615798040578694260884388362302416629923601313503442509825,4040782583748739252703300100099,162184315222353895374032518914072780804,2535607091896906265157354627078,3070215825937757376390993780745,766340220938508258077226862452318098878276551270866954,222465965398034567656087563,6277802214130541280750677074663344806379180893825773477900,28559821554690191024149095437082649,276870284008211258962714696,6277790243337075895436423586378885446670411656263183507529,28558900509164714169720502517014604,2297839180797813474023931682893,2535609505025404297851882610766,2535602251470738844645074444367,1822452069758609631605758140496,85080896402679373814301015759250825434,285334978318753916881772763,2535602251470702782861632610529,19960307762851802840660115499065585,28272154977407938956662074452207852770120039877838798699563054023921770738,421296576079443398373021652281547976966928597537630901403907399930,291385805829104797376520444,2535592584787088897419703755005,11419293827321685770051486278166281605607891203,1897351106578013047675265977591008782367788097887814850687782155200613954027397389,3451261551242800319471793553901849127270812716445153690067020786573590,1260185640645902907242815131148271986925610843676156184,16530282385046878003483,2248733440337309546491374829143192973844769,2535602251470432558085212905763,51428270719527079854246072493124310965656327471229536057041194,2248670961509706490331322045985120718823728,6277847115846995291340008593888355044556281429176192737586,766340219555862055768328227677103565974078137900081459,766340221161515710062533093867675281604760166330671412,766340220626297825297798138470818043061199490187141429,766340220893906767680165616169246662332979828258906422,309522350517430324744298808,309521760077484979773546809,93546542763094115365441258529086379645443121750330,6277859084447628510177756513945571743324780195298661507387,305890997725591199973974332,499298908349729660140626237,309522350535418322625667390,2535609513881066546688106078528,6277865082452489259975596539284269873700161283860783833409,461828407164722774384025922,305890554174958949322236227,454574852247034997724979524,1267796893239991584389442707781,51428270755453713103114328028569679558170553899498129094746438,3723869934872273547237672100167,3644649025912980940604503007560,3451190793140617548420663474498586604521553390901192625287120262668617,7302192384999163925776390898786634,253902993706008952314097039338230456651,3451190793140617548420663385175820434743333974601099760922621175439692,14006555869630926306198934329489078019416695117,377257187873421575842309011673067435205909614807391241463979042187865219080526,224887063754246604967485775,153549960592523462425420113,85079760439177883240811205956677902675,34015257187777038962026897552686460708582884582620672309202375997537853783,2794063134611540089015853702012514890313350947363285510866356582517345584163266905,2535592584786602444880757039450,309519988901836724865343837,1911606724244071301171686973791,28272802095120807866079993418710491982215260096658131134201494211485114735,51428123567026428713600649766781165981407269157919190393692530,28272788620083786825716039378794879661700361712048877445219955574511640947,309522645611318701143826805,6277820169044021976517128997067593569982713915191210680694,696982703330828668123036808334367241249151,33509036562723595605970948387086720,309522350535431527503634817,573443560406216689665885470750168270506271806401833464214219631867029144455781999897420932496412851872163,28272963854799806384601242244259581670407569186950737350558427371191804324,6277859085909130147508659432149256576336805740420294648235,6228780318677955661302660395447056450000298297800881283504,2047290269562192078374442389193347616776626,30994037658714836708172532666966451,22342589627988817196981771683364081210333289584732381575304224742188906289540260831677,51426750319311284741032425834136867010377578343515858836791772,51428098936340795786882033390458545470316525678846193765327347,3090592218696462031284370711001316848142276629136545959450779054660076204099936767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14210156923473478468823468501482826961864463566990220001091050000890503646545356436326301167299878545218431321585605727122630806721615746853379188628883750222520874943168911155147685322520404183861937821947613268706725634573491761219251329937213120699942547010005007637957370392590501777439337930510923317368714484583436993502290050579212630738877729432658192065426294411447663983003068491020032537494834166957494161543481047186387564923896075052734813770009165053030569974252476145658676681250546604499890063430576657839241555613092351674561244232335981522989299080838471020671755437184794841388550428723151777774111203427574916902857648591231879859600577396911631804784452708987088755552135475208661316554989464497213986918784224344666808632450068140198184027862438246124036148260415530522215670586055356867803094540468853849323067839702211359015606604275603772783948388992314583420829650885977905086258040057939032823376906694236011273205749079793457040633630024917089568613761675676135976697068196040095627454243263629524787401869581256265540633266673325662021883230886407808309461487890753050425169879821324785526090792318808135849609156310143527462014046809242665548707201111221258658661737056182587825245608763532040696239911604249571555154652187699332474409617563870557231708073010111428169380206097279771479855054955567249945097942778959962676666858419438347436118661469916052574420645781763428044162331149445454657921178906623206110987146918981432758951348743316707751902069886549500376614746602848505452135425245628115832211346592183447844270706155998140055757421333556888562419703742027561940777126275798764014742910750451874697098379996853856930082244518497449059853726955444372597069321327682225790525879659589312332881507976073230019753689370467641896046198567495315047840380335074366332683503012742388181312247925252106017218343139735616234865597177652005484824653081879183298952247613458669347142241402603994206917434292561656092461192027742153388556484060828639568083866381272640468608456566592416126468290785850447290831467725526725731545791437786306366161106851235935356908151519099891101018413611210918374472306895301080569600574426241692614259450154399671451413040628265907191113929682765416816918237396366688418705540922701530561623001629416910384256881464471405314979803404824653053314582978771053169071012338360728958765528856616611557567924884858332272368599116624791970472296102755455526702326782864451234420322068329757816249162378948372975096883425890314844220244919959827589419622764578014426861414088584854306211433487482980362745565183124005152555596359213088167197903353112765204240573347950504682176272709145896972029738209300563257551389404557370256273624072276252482504311268841772808404785205718430671613283738005045561035132749209006999108594917186093813370623700895642535584731026343899820236521341516256916202869781757568993868160175000432229099986110693864845731779357435932585948646488816887427623700248177191383877915081658622421645657243405822517438780043390452611187775546962606616446806913507728759246253821501190379637142044899579002619262662020360480877715030918314917739203392802836644468028888653632705415407463823032425675783817718820914593399346)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522350427358332196889345,295011108070930515604153091,9367540670705538794111854443493436345258831367822531371781,421299991484915319599914305159718071063860510912021206365675856647,10304672444757948457363901308773129,93544713889625717894946184668036707094778189587214,299849024291916392299143952,28272154977407938956662074451538814086593008762866275676088511837424001809,766340951912508604738478239806452318983482911546024723,766334374129192001667652223392757688678727911568974612,3451268142100071586105496504868807581400879445864685117131135179432725,154206675261193696308501428277889606422,299840464822610166902301465,336095397918854265183118107,20447016290455841378974566117942045,17039163277808304350459556160447869697264657182,290167877674017455007474465,3070244840157410102094338925346,2139382855178826843498389611300,28559841361730819590233493823071017,6277847120231277195880732204656031286521578130605251896106,307103759801312864211084077,6277865082452845837779851965016303191296873452206153933614,3451190793542450184106493553035195138495459192624867729943583127905073,2535534550886862534286651204403,17083764786811960596963735090885363938957501247,51428270755453713103092548627696355676910467781728976382600000,3783299521305122776650426032962,696978714916545803743623462352656141951813,93544713889625717894906558497225636252024946697033,6277679482337803253217301488459751462356758562327342097226,299840464822401258619282252,20690494345853826389068939088995150,550802340579949393653063058530078807986977064938447700,2535592585820304712929216013141,4558181610442859351,231612119831108623680801800413925599014225555388533262565371000800627354116957,766340221518327633239022955174178142142263091967435614,30507259819758516819912509737411423,309522350157098365767033696,309522349724715409822098274,2535609513880724202739897115492,309522350373271147880817510,2535609513881066520301169189736,280497946928776286155481962,3451245100215136218326080682871612964728354654852028433312017611629419,245252951014500257569193465950643168112,2535592585820268668738229019508,299844891680778949317239669,19797890041791246993900453969011574,11419370061871531424621978037797802466398348154,309513494981273472060662653,421287938272480124020459540712489135978565451988597981274908369820,3723878399419406447471489754013,85080896402675740247755807804422824863,6277859095411031699814200606294223872185322988738367071138,51428221679669773260856199835715447378850799552043653271004067,6277859089198936269761333674557928111430479054715321983909,346979567740632390647456678,2535573241531235180188105876427,6277802215958711890422525463521376967122427172865537614799,766333278315266993073694789873904170996376300831515600,80425433767252653926292993715573760985,51428270719532196938828399710947479570385097125534643126674431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 87151114338390733199309099046898523310684346193797056409003504725178220446926310801199538138377326636958229103762699709078438876914958434665925417553075355977074662393485614563919955761453490703505481429090366554174645751172821363180007019707666726757106071074339677513726553202686524674559939136281102699802238480730696437997243430973030567900994864744607420816106595621219612747265822726212332005596715107929000598700865718803256720179152739653783459983499821674547757787309647011059431241924282677098505178375465952364254806969796526315607370262478315501657248544247372451779051608413803580410032455728295223567365172655430235779664862294034693575148671428202045727148821886992824821878954845589666803660588836350697034442511131738403638528911124060412675464111195460319954052311109947313049317065614054335219500680294277554787799947960057805837443802344647046075464287698258645675048853997401844827115640900558178203480586075663395153845693576244008644907275861345234428796383689044655554293024871008761888741264309972391413836512255533207747572626288291060370161205999482096452323742784799798715750898762483181309022210965479705943758116355002585416020922695394474188024636077045319871084361864447038900394457909988345389043968304587438681814520797488409465574807134204437582116696013346732114890930886754772166049251965181677215681129918734412825568479784720660243838396261922509927480272869901506913449789242782399892447384033296535115896406095391198011479547058428645299567315794429368873209262495535422620519321318777438245808088983411450337044907057342151475372177650344036294977789941900420620163799340624072751170133183351192266153187860409525036303949025839549187710895896451627430351665505065750862469884251597854282958829275702146630737603178235807823168624657977238141598795767909134827477019119888012408057673750661071994210295343445063502477371192565564619639339024673708697483604054671514330401213881826494129277482584607029228185521567764083271613388913657062458857342064418424111058407554599770640622988586422139197988935767016189987140373632869027711193888584569845173464376472226034164240319105007129955019803732759063551486370855989394561340297326606626824501099671987317686120834151423459224755220246516359532146562494572529091095259839424002646011645848815778693058479702283174554455410159966561198882711271689213398093197004252066723836225072381079902133903615976278004881782011401808735478974929408677791195245636164385207116023887772441458997025674873879040273874853963242977843367745916556907623279071219388791319946421303916000668763118559131148912883859812484884691259512028724694970657223037520158008876157988577668257639468116131539941257108190209716442568648092252501072681781798233912167773916567196189658303875425983152112750745439720322031822361588126645806645010529095179204066435262204406836118165003153530191130227832215755032386485697996146514899557575055630200145431511486132149151362393749353138098454253423228154178489167462799043990378774660452284628967798473885)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535592580064145857029725791233,20771574470293639006304644411958274,658865096222756300276057617078242356536339,23204007592447390921342438517285913,2535607095586705448666953327743,2535607095586435243684427375745,309518217960358054099690641,10304335654941447539871924840080571,18824057038719933631408865756587200,3451190793542450184106493553051535338653340877961667775999605151769860,11419206686454187935572911865509430914222269949,51428221679674157899681557416138487053161220170888606633043454,421300393955117050413429590449045548532584800563148424887431210495]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 50771844650401864875212949788588294595762593416793200014032568514377196914893322940771159737440057574997357193351007685137335699062197274700284049215240103052870784057637990078984671232188941392120563559595743427940467193083113073875843419271978123120539755132664161666485427115692118408876705033996326979556741739188411853641366114796836563632398219455868779498034673251395276776602968637724140582774056433311669295515597126695630890613588574365516742831623333910261938761538608422372604942627190650461288725668081726287632817946522935884537075987622908519765361046313136922760539941440949662479649125640345167368947749126709930790860692807396153328228693172340691273411375287264308904983853413462956503502779604238853145756422177404052220255534701775962122690695426568171142004917959888826611762630636485322358157099897829173632327376963253429229060829814955222118556869364338448188423135601148894961678942430350128342039304837901391229449166978559707463964231888664341850890480158376341321636541112661699471204636647440189028416702817875314315640462620436910443780464724671778085900353408317687697690488080294031253429263761849800973930190454254801072375765228883901870917410197638778551463246382424676805472634421557637939869557693701366758075667033934113090891490711629348755334559043176472920259750307153074911841368390022714060289115708652836603003920055780652109216148364741302501186024410997531030599712743076272456873365358846680305915150613318522790673132240928898222110863919467847876959351140047280935048625246650823620117241718551630067462535438154097115059819117633592986262721077129144213907763641276011426072065850039345375964794395329493683992469969630278693451597494931418132354230417633270952207985102582601784065811419487181122074651836508204294900356318156765284650278367328023223786012947597644096659734747984985823953949828292028314932308899115661188783481442905149608920178492696843746649144167974488687250847968444149519604914107394189735085373615112026081096248526090630913293473663690103942965307029298154894755147806865019536233875684462636071111332958830068890999112566305066085976561204495956360085949490372907451428344919466461669787413000515117993063484140992294517297535346619001188757727819520547302326210091687222957034228413393270940450589384240233483349404218472145182007508349873535835892701548044735020248550291930687523361533081529322576259453371764439868201569792957800371941351443716078975136115682995172675522095019283866267097912814944189309704347318618512223792771536415148704382385157393230227108237446150039281328641388011281058375031815623442966113344823225308158362273977326903436993764675227885057612111993213111022336155074212381127720076800749289693075504404802757590560684932845104735387856781763512146354309792656976429242379586983269241890009463991962057845096061662183459151652836452880091492)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421300394028676836374992255650246205835799641376847902752244114944,10385792145795528748373012304930306,17083372730348448375021613381320270106566731273,766340219020606056719230730260287703993156716195096077,22717259503954093588206726867985934,12133042815827785082950561706269047261133055512,309522645737366702875649573,766340952447748267574696135268599466700289005143336504,3451291181574771691636990884587553430185315672591123344647454188775262,93544713889625717894936281147722424052578996594571,22717259500327316129411219466266509,51428270743460630354922945770737965940078402497424506898884531,766340952269146298690482086741663143083864475406051301,93544713889625717894936281147426771744241378273275,6277859095410808692362215300062808515002596505123307268095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 362828001955588806463740953699124399759381216041622927123582346224990454804715019505519104215221239463202964605855828834691996523138988417925856861949847303681618327082581902628407972841168448607818936162536431026583411455773234381597492963547717565911769247427025111576748599862091778667461978574310939496498869795048328179066074807286855260888988991827277588965076006616741076056633216386654554988480799341463742147535591331035401976746902414900059896923238912973541987760339478020268898090156506513576895521117768387291336316700503026533428824478465698286586991943943184463396167626528259508676768435376841048748641381190511864855928795807258126860722311249149989429146744452599209214997481032963467974000299516720848630603552530478216009027314920068681576824941319528302797909461736628401462814845883020412636666170225258667473870701019400928700754441598264182321573101310672223004388591439484023379472334151024229048066250853787911711621116201591831650586391400116444163836618533680347418747594424204481664537992357703378588618277673992195344000150899732849171799094274940435746325074346073467821789095737589180327400833077728242335893567614655421156647082601267061398237735920758272374087874883323638825979730574981641553790239174182023950583244973456164718760306280595830654311888506553276571083100662118926599568112709545690543217051846492041810981117262975320230806769088701238017612395571601495244669071956593903241375827165218249649828767195926373261286102780179498818249173284453487200156906036894369872773124015919768738519394293262170001768267737431548809599210311392516422750803411490506475379850442570362986335039667396559496597969335986150090070119577568993183521757804715727042539407767602166193746757003282054485136715641899206031808528908643422565894505082204280701372578515091351029086240131320599429506817670740006985485784186972384207662446774721067730463932403558171153346228190471560264123848424685033722679289940858954820145156053581578106004995486186236108582378904107467671348284540973682125564759001475240375095811610095927348863361910616530689025632108572185547103974605518216705685378246064376279838970642952039889838785645480828474764252534431483853204813893293185037002518966739307879494370631846387837303666583176157148285336881692007290489544879212810653592977440757299077132521218258794505130807846469875757313761869856395545456536993729745188350481620281479134134601573916954709002695837677726665502705235765952364710887973240431258454646632565870091403153436394861740321698101806299976482000773775198073957432941106545967996893544939755857821763039923472857611677277149365780519191899388879072347063124709712355802343910068656436834040797947961577369834045567270728318070353727178786016136459132100544824632369978551734361293297852013012803445272512918312876592828337462461124)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419032457229701891471714007254233583510235305,25070019017977687357384608017164459,528176726389724575761953505603520090122413,2416735833167969238120587765935,2047298245255517245697725011632884347087025,304684728399063645894781107,85080409565408413800796561580231370934,307104351141907758397040824,93547390213171121252172624324460518591391432321211,11419032457229701891468085754055863799221987516,2535607091896960308361741379785,766340220447891863709553153333694822642065411285592267,421299991607520956487623126204933052569006543279494199468073822456,11419032457229701891468085754055863799221987645,93544713911406447996206417632556470193542810446142,6277862078334669251945006453722223252214534891487972698434,421300393734365838165805398118033101534335298448771189975429818696,2535592584786602453675776190793,305894244748919932557601099,93547390251282746347317732232358474623749472004452,479174069358306724394671279733439860451717,2535609513438434796097339107750,51427804697197680465456747321974280017172375135111324267588007,93544713889625717894906565751666592277823424440744,93546319581394295813277654451694889825795640273321,766335836478393763061502481852213381541889674585713066,93546854799279060548233060980930286113863887104427,93546854799279060548233060980930286113863887104428,93544713889625717894985806004324496477246773930413,93544713889625717894985798748998475185613494954414,93544713889625717894985806004324496477246773930415,766334373014073069320437517474417512749294329456372144,766335836478263094632604841482243445692635875592513969,766335836478426430168726891944705865504203124334012850,766334374887553451364461785601237792168276572629248435,93547390082502692354532254354524669337592439122356,93547390017165819449720499537810937096572381833653,11419032459223868423519458278459728761734965686,93547390017165819449720499537810937096572381833655,11419032457229701891477758636352306729383766456,93545249145624766343366860736036922853349790198201,93544713889625717894906556077012976058252918139322,766318296183813880995561423896516690684392019108178363,93547390278505335700992809309428443218290928921020,93544713889625717894906556077603415983799699646909,93547390245838228476582716816944480904841180621246,93544713889625717894906565750780716216721138395583,51427829297943355734574752448597419019425818904282746605414850,766335834515715844741226456174664905156269945298233795,9637098279260892955238281181228506473348209958656537668038,9735177993876309842173215390966126261099809262476288207303,766318296183824771360936587421937110883553704865573320,766335835942979873659579072223027429868737709531867593,766329988509166521129553641443797848927067032878721482,766329989044400739447900801878437077664921366971165131,51427412378339218797909007584567323019407393344529301325097420,6277808190575888728693450600757606581132518366713698724301,766340221563038018646121534339993581580303508876700110,766318296362252513679282803076626729342790725421902287,51427927425548456892745474402231454722652503293214097977780688,6277808190575888728693450600826937267961471634464356837841,51427535013902179274333370194476951669609474046638698507151826,6277823168044891103238541658351179150532041579642138012115,421287938615798044598359161114180892482849387839336364217351678420,51427804822912032268383116557988185678117470818880879255235029,11419032457229701891468085458835901025831234006,6277787238488326728109020237103582378284362198201033697751,51427706617482334208548166141614981084292526468553693682084312,766334007638647400382477401715532865507046155506559449,766338757518979617511321393513499509734871440580553178,6277679483068732548635037618977095347020625450063344576987,51427927422555301628694766019872850268994000120719994590210524,766338757518990507876615397703244778100318099859712477,6277823170604124703896995271982470508573710206448797362654,421299992245039103315200581563920643536472845328962950151856859623,421287938615798044598359161114180568291143333183443541698839456233,421287938615798044598359161114180892849315908570580938972849121770,3451190793140617581349758247847367214305062887788933138167052787395051,22888965198737736409235976488159719496011492557536577694142837853194073817100508441068,9612578350607038733504547628794101533642190497905422772718,28272154977407939226417219566365632238863315163270284642104319167460780527,341072159986760264772712834002967603155586993917565944036751595885241914141169,3451190793140617581349758247847367215440858007672023017421073390283250,4152253074679814326423318682562137305850062716231648933185300544137716,309522350157142350796564982,3451190793140617581349758247847367215441046185439064821694445093202424,5709649632595774930515625438992475011876170235,127330109414432427042497625016675099976774433912781924838511213092429043664394862537878015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17328024052335069116616796669052065353046707216613482549443566648169506015093025581619074503179228089383947447007730652960472031139043995871371701700107926544680851396318000998544318859584587854210459812642041275670220672019841280882488404006582852302076320486905563113282038735749568599727257355494871109370032170072462559991939212655592574360848142571252306116717562956507307826230272851953658606091971590058261272454785821093117830559005485015602821829904945270495667701088510575180636666515794372465380850390959639743762994770997576651799333603456364340117232818631218967728963972942177217660967390023192750589846045498943757897731407781942030027056803421203329874149873220535366698711015794291950467224915150173218110567561679438344165922700120797460807827895976907795071465129990667135079510101732867216812497497805845333575239854828757778982954882096202758223945876447841153583223648187792820863025763721029144020838202618945171170057874958112106011422430634137812331844647441552524639082195567682877191138662557769919098665246568211639787366178205161990213702263309380238703146949814516746340410415527490901938068396389128398462943568933285472808322428659740718693841391014103176958492792054718969223050285520774362999525862580588684390763755580660466705434785363871001448393353595300048648611581189689201939967178750689586712813770023503952505379651632351701075592219704535417727098137882766348777057379332453330716624017045159386295678573371193715076867458649585739464877025056930730544455160530033181516521408056082369997181289073821178326234304156479432695842629391129207600972547113792489816575532852161792588660107249947197634231205691140701452646420340949372406935995026295835705052755854562060454325306326868136309001887521921567285257768521249061474290189144142083960748719022941049215622617670439077572317868081098024382010773189751462934831643395768431981206213509128839283843009705952214091592612956393038122219616860067933130935632029829967498486682748017962213692188107563303544116152005451253071745804197450348435273119413902146009221776353349503240551162161576523786349685126948349614086556408350814345125591788074018208226908246055385856178100654480163834223247023666128589816842605427717335270051992217895284577885086278942854166974883514240907042003185603912991032425536065926877332713935592771590446723376011911794911297166815989451040332600816407817567833969306625603312559944472239701566763224313821393216640918682784756568004625604771947957590250491318910464964100913852331796098438818799772713951611928751841627876347466206874522772468424388060039846587554515175578284353703097815071858129004742045985535205769796199102621352966094451342918209363531883351471074540462310592984585319913257887821568929198752564830246757939800916024558848890454643881666629212713252570894525736151634449873157467740531612123152067402507418280275339684843142753468097075736550976755026525246323884095410079140786853547280103535336456046584597669057406010325433029292166059823981574402309975310736249228722431193934371709913484615541774996638483353515325519592747195195224870427598583272151775445503095511782965343386892256744060535538482586312564237004264492578898741)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535609513880724259922824276544,2535534551182082497060310657601,93545561356057545772090842236092433597675282508575,3451190793140617581349758247847367212763510615347655056303835949706016,766340221295461743370978466734057446270836620553235233,51427559497910410994003892581695243629274493286146454265932578,309522350427393520863947569,93547434618654222344325778001285594725204968745779,37783454024602115386164,766338759659878379159614840660403519668582327579454268,64474454409112588224182001187087493949,2149287585451821041273694202687,766331816322898932927817441747933410320576668912462657,766331816322898932927817441747933410068375089779714882,766331816322898932927817441747934295944436192065760067,26861197825991664905035,37783489987423336541004,766318296183813880995155755891357513951867209650678605,276876482906941517497281358,461828406966557793710746447,3070233959382329738054484142928,6277859085910334534758673836488108228730722942641480543058,51428270719527079854224291763023120058542638343121217099541333,84415876746694950045612314105944189782,80427462463830570632266332394844891991,249914336579042632531460572692985195352,99061640025,11419337386787721847617069911067638701655337827,4248752881947676631532667874152,6277679482337803313111650770287301451808013976222536444781,766338759659878379159614890178005091083793323544423332,6277847101595391801892549129738824432071989564970106235813,15254214270175963456093280316828584,10304662544862787635142154567592874,51428246235523233799109958255331831713460166332031859183463342,6277679482337803313111650770287301451808068166752623012835,6277679482337803313115639022231656003495107838621403982839,1043088254380183687124521336630997250467795204658385153945475068642522681272086245849187494908,1043088257840599706679850318466133087762677863222599977647583107315327100022476559322163489791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 106291390840293214948587478516902706854705969512886615647314505160224423922247079999827375792854385478110909960721845095342000585463174524144489578236550660643258600404794059693090698861357582699676288994870631046524834575584678218956884617556796659633624416206557831838752457673237316227909796422023142255237509194172984362417428819455130260271014327491978078461161416797900832000532065423701510557938095776748414928194503409073064115769764387595119523614526892001258660717836778175802037452809746423067533200796539977755849269989412776340770578359137895511826435236249128510197174946021685375203595331216149446355373149518682503866987551273925389078501473631994379998556591597239259084418195455604243158539747390348654929497816904640573250551804937726490349136863020725472135351305942793556590138191538992623311161908744323574244408997964467666749347060149703611542079427118157493645871844321938505696531818008270530459757486033769981913517115736830182533029605549434995571686681231370708823359840844727601588227253688233393852398591300449532188125305292665134072777751972878826429653660774689024365596427314833748543222101511972452476933511710386872585873957263228783526540058309646512728137033230327104426644470546978048189581861421545868981012840707656451655073065288327827416789651954264197871071770994276647661315112164120890800342888299635921327636039498618138035480456188240774322015745722108957725502059629288034439291594658568155833012404027005374313777468048046212359937292873039016265871994797122102949419385190193325905240800567167060227155997672915121482115446351168665011807317832598716084212351515281737189450153586310416932072966126171724958959234378490688872918047981457118808307448992716986606425320117355671596937146604661639797907338077801246700908118199713345866143903481323596469699574001294650886137580458380301828319669617517974059849275111894575476515292085649222108712133902555849786818814307888574488639537054124651241165967738186516631006474837506899154406107512373145829807445535676621802578679106888430505903609745147441607474962038629655659589972305890342630708699664066782243953260257828869875523125468364637672059693723098650880647317094088522617059849276203614107890319597933202548371873437464223299480167284851311576355587979145024240066519897662354887250660828791251559000241362422008048072327697121740453426468484935264013223303013072408765144753443037766326443813110480244185915117617321061869509805467506547822431398304261784764770417314320825564224509167237490878326034841578936040971476862732533170889944706589788879609320190313679627149307898340759308106500839875633589299761789460107737833504393404350108989633919065986426643750123838707344174277089107299436335091659812978405682581201380601018102488558167515406910727989569171644209171107126343479917273602199389982074227151311873026877321587245393676748725702285995083799878587184312164084968890818589271212815638114603498721690434988494039843174594125353039756931921246717226960314195208947787570762503847453940)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766318296183813880995074556919836603003907955007826973,3801447146244123679,2535609513880147702404637830176,28272154977407939226417219566365632238863396451381949238789294948509428770,766331816322898932927817441761233365403912651046005799,309520579377813059704040491,766333278002964003490463570640013483842994832191925299,1043058414560995810160156593667244407172771197764814654813477735880783198757962551567026007103,231605493574925838142809862687667259219079240242461742717094047167028673031233,27452034149688306281542,766335836478333873364924396682643827610981683380497480,51428221688650701134465031047505814667063821081823453228969045,766340221295494410478202876813250122903910662939225175,93547390153281424674087454754906587683400227105994,93547390294838889313197855555670424375015803071691,6277859087371746860215102147509456320611781473034860637389,93547390126058835320412377677836619088858770189519,766340219020606056719879767367608690724355838848019665,93546274979903898751922418143640197047633267010775,766335836121483838563339281310164437292575541245127902,2535592586705766480247299550431,766335836299906133705196471488696425454919158167121120,6277823168046006292952279810972108665900135003905571826920,766333278315266993073694789883575577553293334229167338,6277808203729626483015256530652007692635162008084301622511,93547390322061478666872932632740392969557259988214,170161305839356538904511919130093038840,6277790243337075895436423586378898746625729179425940319484,93546810197788663486986768236315701967492268567868,766340584396015389444716773386531592367322212479675709,766332913118111170783207120041816986885710078616677701,3451291181372653755104379268097828080490765174229739834410729343003980,10385792183277394244725372342644045,6277739348002763893842391534387241477633755934360929185103,6277823168044891114130236018181009874657090337170156563844,3451269787403957906999598015419332901438142174927096745724639391919495,93547211720097247075427245392090437901966722346377,766333278136817475342483924627966519422355175850257802,93544713889625717894906556078636127251019705625995,766340221607590508382346165484326292182130057266212236,766318296183824771360936587421937110739438516789718481,64474698045615839901303112747602193875,766318296183813880995074507396187154440353430004051433,2535573241531253212178801405418,249915310332807878777754334330743434734,93547211611202237038203315879244609637999376215536,766325604004232747690697730525326895312511469582953969,3451274723917629882589980517932304553684682440763698002237792223374847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 91138874852704448847163946747377647425767399604638695845412444654745396058261412931886481570740725077928263360390655978190128404699548397735579987131451620330776608743284809552814148936182030626196649487834596355754952457591053844492874658999250904140967591879301136788927399290962484809753731999370990804753822231303384501056770556797855963468000324879302028727448903955861176892212862466243569470695918739365957329581124062425763722513658345274545154542830135464054195902935353769153339797470716803722940675495133073711275518789386859705301712971224604753298188410318855451333889334828773187322305442466910119487081052262504829567685610224635302507370488854879044256493035650763005337178233202637111130754554727113344498255508076056762726954313868550052006424984847660813355199863883658233101899613600101061021944729844614626412196738899467605847534941678598982307406343678454123692091943616215566100344235068565109845207786643658464473837287388621668320143212984676313074829446037188487135303227800047491925254574668527247639097933781295283243735951242256083957302055029937729462569603235941294431825365790182078827979049013029816121543484721369162193792405176229357371127737306129727805210910566500771581191955326411627306876510615149227936855503386101126777740098833663720911046907705607528849466858508643822122847310246825888310004771449875192156187402527012104528651985148506628028772460931406841431464788997377465212179885043575011690588439403214415305440944610699503314069864518059515501774853838182416511303457999690074092202657821169381068160415561021516141199858252878538576155727998561917720014415893251006240660359977318797045232477110352255536993283962475034032003287610750312976103236672109031512071567528521952492536723072190100188888627189863651161415195090734350849831152063817276931159471426451571282167954608886693215511173059357284266089898731897868996176358383931393760296492687528991784009458773596439019481086644509652274845942680961566186508127736833304705424897623679421667683056893967425012609351980109648221838338294724637435646400871741870575589120282747617211872166290455352628167886843181320490852311951940241661835566419487989695371283650094442722560310039178639771038929262556843733879259756223882641846348756341080055667726382310578909106927144658602676839924556030687009459458864663555569062428761065379196596790720134551739535590533730371170770525665869169169442450625809629103373564757162100197233932102627831859818724302051878017053157387885916407372874092630771505785940014922032854234771695586352593699389584753479710625178411297394111794936149416338825519775124458343376178210932474201998076992205834349494106908677110156634180638244774814305683819673004375281760281089232996354454812944028704231494500054438160615297888253858164422532408771657578711794712026844252126725292626984819439657922712203140240035605208646555289453257115498678678177566590437452124941617119951597416829084226672226326577661858372473060371337101599122007051380778485980709933683739750275950208475684511467131001603845639443037274995627585940535102159108332691376901627549105825107645846061)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277775271713767750887154735652146030938103999409480412760,6277727379401015637744717083212572953212625434418947173977,51427853865776745194051701490332928271409741399585931746750044,766334374619748501686125323726649703168729734549220959,93547390017163825283188448164990790824891424058980,766318296362241621984922973249531152171907411518828142,231609359078661537273446691779034204216799179936825437496919622152480915598959,766329988509166521129553641435333596707832013446852208,6277679483068732559525403399739290404084676865556582116977,421294367201745450280409921960303613861224729045889153000971578995,51427780177269757362053679039799807898196517355223147028557429,6277775265867002938112509308145686685637330188338011188857,249913362864823781420832196868780633723,766334374129132107318451614612863901170465781417651837,766331450813647012733186483261698412787349408468840066,249915310332793356762895686434809458310,51427535058799509573138707841694149727026468067637703088680590,766337296017331394914043419433573877600055042558537398,22717497208995884089878825501667005,6899471035425478200974733384159922014730881489839955436151759387889491283080644134056132798869431678539607757,2047287607698686360813838308603574803541712,93544713889625717894956088188055590030218897010390,93544713889625717894906556077455878060007042199257,51427412453169929595522660820969684631113103410626892710424283,93544713889625717894906556074946778458270444433116,93545516754567148710844559164656446835266994712285,766340221295494410478202876826549930233150070301535966,766324142681039492659737907921302234327875798649155377,51428000985347572193154105714458812605571076687293750023958323,766340220448000758719590377263207667947885433577680692,51428050010238007009101129121969355393201117769345138915946294,421291956573960789967400808576959017949650842804163126655958003511,51427510458053103285560419132171848899482054304021026163797816,766340221607530614033145556693552172333391449840561983,766318296406843112381984278964604806828044177559138114,6277817170041859265000784805120605529484195288230124728134,51428148134848491223177851530579327815124554046607063453675337,766318296406843112381984269061084492563016376875626315,766329988509144740399452341573778643725679864373981004,51427804813945720838433401365053181785613709455409584409030478,6277775276828488225546266500904738284207682599451301916496,686226827153262230863363159766199606616312217925397516678228193110,766318296183813880995074507365964009130155881161699160,766318296183813880995074507362327048888415124097576793,766318296183813880995074507362328229588146429338464090,766318296183813880995074507365964009130164677254721371,470665730144184239341062196851186690215958005490865491616062975836,766318296183813880995074507362326753578356168903405405,766318296183813880995074507362326753632423551540113246,766318296183813880995074507362333246994423892654468959,766318296183813880995074507362333247751131989515054944,766318296183813880995074507362333247751123193422032738,766318296183813880995074507362327639184225483339968355,3855693661341157288681981516604921363652910227071556203669553861308262,7601944200990992551338396329172899514757932082323289583463,62275126894518210980564142728584363110709849642280855100239720,510157839519893184352781457232563102018623762949406431344644108137,82964454214352710778166904667476831574661883645059069236588394,421287938615798044598359161116840809481411721750009079357749636971,510157839519893184352781457232563102573224527474325639566491168620,3451190793140617581349758247847379843269166386184812597710893976530798,421287938615798044598359161116176195156652317229429175559117123439,3451190793140617581349758247869159911271605982332302981605493851336560,3451190793140617581349758247869161905357107413567073930053937844236145,3451190793140617581349758247863715393401178018359625798566932961341299,3451190793140617581349758247869159911271913033774449442412490708889460,460792702800257003088132381755842587215799956976684337841522388853,34236113070874738835854508528811349434567943281856383485270887271605514102,3451190793140617581349758247869159911271605973869526934213341665832823,142249988832057781981946264841442986889224530840037619227985420124137352870279612778360704,51427535058799509573138707841694149727025582623922165030203267,86780932069467812682579064636787122513365298216543397165707144,3451190793140617581349758247847379843755874889611958399572790085201818,2773248033166699943673446281117,5783329848042428034000673095326826955690621276461181017960989051367327,51427804792990709470314993098910318077639587345619895312592816,51427706662382222224421813663548355508022094048598837062676402,421287938615798044598359161114180487290267610427983250088458858420,3723877189608053106897246236597,421287938615798044598359161114180162633028397317948243248828690359,6277787250180652069860118244422561039285220944215002197944,93544713889625717894906565750780950403901761662905,51426750319311284741048759387830201718010674180554054388035515,51427755753132305635654419148976626334848546549876087951077310,51428172591910286549172230796463176946288811422817365580459970,51427535055814758077307123342298905796396041635657074785791939,421299992171494273995439093999684090952181466731145578985966415838,766329623133735407673722790652567365529827788776157152,766340219912673978944818197936837583612115975386050529,421299991607440132158387800175149430834648576973095393449930534890,51428221640747060228152005597285512047339893019990713943076843,15542781569972571882011839653063482153009939160418728810749616263520467262833752059884,6277775265866913713352314069069081888217455713332252520442,421287938615798044598359161116840809481411721307287221588720398331,766331450010782071302370545258608556103617908640722942,28272154977407939226417219566365632228891508818659880702770269427152891903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 51650260326669995268231786582540653760627693990118708944080308133114981393489438499939970862361346735055253468230592214216849034677791327519683317309840119166504964308046310841969562100618909250672865202055992879751031123609531269821910255032191601196785269816645169546695022508804155279381931276720107062848333447290219677678123360010143738770491153953004654693391910892592839713502857012047757065486696682486336853440443569060388565943939986506828601693301019774718922316076548969050935200128835499502486386749063988908598543729829115813818567645438919744038686206939816488770103953392522473648564588141998875902120302802516400000148207249735428849433224147894112150563540794955587661399328856423291698851714079793643175705574750165264262436191037048755267335227238423029156633556848778909728884067991061909807874193790818558993998181496279897818541820591799788925244848792617136673533823418497023044163489745756572599201902230023041852293751572789113803383265555474616078088699490458112387188516274276875847587870254753874654801306852863090277682916218019535334220047647097431141931194282983375884013072992556332191835442193398130422121969478576160195240774609468647812355622700408682477298818704237165022908614370003010652690308358154932716244386435437159312333576268014729764752698365980601946342447341295734023608639293830625077485931667807442998603464065318564154050845274789402922051805387254997188415097273405808520346741634640670120141167452703213431372031395477463317261507325707322774732919505707832956172641857973279101476535992569429340764108717575371417394222820221557865233483911992338514244313217029382789085665529791111220353900458825438909502017842378862605257690190805807200306358870737258131856904911731594431080676467057776312885066519753045900564484001493453361635508150657982686589562138673118866163570667980909831607742904133856742470675828145902704267135854127631879069435238251236500142313000559384432600905308232236668587707284486276727385840457533633088091352104586745622911581082418662293106681094070772517073213456987956044396858285987441091891440208885626987006289969040037842513735703091730873661591878132384969080527858270130224107898684838543813357173845891780144062980412625477427916944611925830673000457125065172734021205397039598510900938843693555525040164564537010778329538444307014973624582654820564759364320192271139741609880907620180709183745788920474575041456449217601037572528010055914795204701465247315111245543061576846730077277118532683175443042966409627269748149847885224380093592520073369111067048791922146691964876279478724197095899557929793384346559947746744634248265125586387633870204222985506920847421155518732601840395297658448707305622319329435318019298676957077038482195536601098920997738905231176635630050625425119134007752512706234266017261515421094000237810741727214194420253499125009216079867603797061051127592337276444604237415082355503147796954196555417038339670815538981076696804662988235373924720767942809543788300471788916490386743940273941032187176013686946254275209018491034582604550561287215517710050722752749349629976539291521438763956490207734871994250075163812964350955164004180153066329924659853524169846471725630307341298832279239785998047741448919649866310550587421313603281849290439482668582240677127398102398009667677279545494903485045667204188176617221855240032442003415726434659805423457689946037048088454861170072461552160888124281808474600985617788509501944249778378686814360676571860086281749862830970)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419201241936317200567167858072629039328538858,2075225851141624065594582337368056349309848222057610791129546605972628212195995934,11419032457229701891468085458313459279800447409,17364500568137025966651095742587983504570149648327725133241057479367612192158427525631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 581695044148857832964938119317895450868270587891296981268564855076852336842895910062692427623985564438734407718539032559795274518803429050539971007657260049633323936754086348573232460270933808080283191393248482248210809702980086255758439478127441381579027781909643514948373633208457256987049513760301793497593108819269930646201340040347796019583204002101482089833360668307676529348882107243664697231391096966122678684794272548513264756251831091225166404385937022361654837818739112856538483549313494483821328787104394689149367587280549857627228914643336765634332467627182578524435516284998807749451928346278314368517959268923345562109247456074952094984496193832011758613375518706820435247981406340958970742813254492765197468028505077430471236698100422463613292290880414314954502502016804324602424750379536484356696799287663544828910647811197118335825337611861491098690560534318307225089423590546512421984381090809267290724685077955429615399047819054215485584938058525339156119424093161554675128103265292852837598592151893520901340837753146314418077497934280164795516443468766436065794000575515171520022975930731268001604925892051990305143899399295492305698645925478989081804134749907276540754337271725298195199623371906586012614040672811532360970360104082953481708381185099836043290695516380249767043076877321035610142933054437262006652109102539309047491309606666330346912353220698973184938391182163100644706229888749034224015333640405402490693511190807923513930754465334696284577055504219080539269464458480582683987337542566693085366273320546708045681403261062424989449985886090628721115742753327867889559367018825782743677518478871090212523823221063873869531940452544700135210479822223334937656176833357507745195874378500772293750052522041932156281593683162882401602105548464189505995769100487467869766585430006149185193549371361347456455501587811454756883145319249151199693100576362759491540068794069450481971664018328120831309794989884455629509154346439867016374185846437726960996133595785086710110655013739558626919098504950575659752018655960463001366341119408576438665201899332220296620454019021472485159824738118743591660016406672261264969833838473931993720788068615051416288851862652859255556917644367180879858531613357710149023779667167712934051504841715814609103570351695330554429388668996481579650430667072199074158220132551200622102661276860496936936068552227288385946565208989896645951735634126678637646096169443791088727111974572560809692661733959307104377328426060233262915743963073729367918513051217089872763281065248141983889577807642970361676834297356308061293649009083988111463555141844624945896318363937939783148076316678844246888783899537053523417531939417240834838545606304542183020623524630885018260961011098590912845629226708412286186388234846216)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393924860501672594173350275673013590831649]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 34 s17 12800 (Replay.Compact.unpack 34 12800 322389850608712815771365460436256241410599806164638786846879529951839397326337551018290144342240579982878674515516082724665377970236572933977814224851943721939461205724281292)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436230931420252541730278214089923921814124899275322247086080 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12833
  rw [show get s18 12833 = 115792089237316195436230931420252541730278214089923921814124899275322247086080 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436230931420252541730278214089923921814124899275322247086080 : Nat).testBit i → i=44 ∨ i=53 ∨ i=124 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436230931420252541730278214089923921814124899275322247086080 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436230931420252541730278214089923921814124899275322247086080 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436230931420252541730278214089923921814124899275322247086080 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=124 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
