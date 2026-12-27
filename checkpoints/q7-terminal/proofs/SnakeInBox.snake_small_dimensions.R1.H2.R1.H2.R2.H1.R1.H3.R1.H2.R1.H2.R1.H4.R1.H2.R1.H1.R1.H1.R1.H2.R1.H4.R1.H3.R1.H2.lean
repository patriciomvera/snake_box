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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 7231862348606289805445))) (.fork (leaf 39033266823171) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844950634499))) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46732801122323)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 86321931657363) (.fork (leaf 117108525670547) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108525670533)) (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 7896026202252887867526))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 85231410240267290920763402) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 1286173) (.fork (leaf 88521223397517) (leaf 121506572230797)))) (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 88521223381137))) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528088969251)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 55528894308389)) (.fork (leaf 55528894275589) (.fork (leaf 95119098552483) (leaf 125905424130211)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905424130181) (leaf 1368103))) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643))) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))) (.fork (leaf 1400875) (.fork (leaf 90067113590792198824411146) (leaf 90068884532267570048622602)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 130304007577771))) (.fork (leaf 130303739125925) (.fork (leaf 130303739125901) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510351)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 62125695688745)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 62126769446929) (.fork (leaf 91880723694654925561987088) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751783081))) (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 63225610018867))) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 133603213598883)))))) (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 33538661720085)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 66524279136281))) (.fork (leaf 66524279119897) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 1531963))) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 1548349) (.fork (leaf 95509714830349899919622172) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399599773))) (.fork (leaf 139100906021037) (.fork (leaf 139100906021021) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 139100905906333) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 106115691405471)))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 1581121) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268019740704))) (.fork (leaf 106115691389089) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))) (.fork (.fork (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602263833815416992))) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (.fork (leaf 69521130762156212991049862) (leaf 57730333745223))) (.fork (leaf 128107132035271) (.fork (leaf 119310502125705) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (leaf 14698520779) (.fork (leaf 13758980235) (leaf 15772278987)))) (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132727140427) (leaf 114912724082829)))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 1695823)))) (.fork (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (leaf 133605361361107) (.fork (leaf 46734814781461) (leaf 51132995510293)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834291348) (leaf 48934106488855))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 67626341195851) (leaf 104576584825608357357961242))) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 53332555817045) (.fork (leaf 53332555767885) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (leaf 139103053766813) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (leaf 69825498701855) (.fork (leaf 69825364418591) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862815)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123709622460577)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (leaf 63228697403427) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 55531981545509) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (leaf 57731139018789) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 1892455) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 131407143297191))) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66527500738633) (.fork (leaf 136904835915945) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 9150666052579048063176) (.fork (leaf 1925227) (leaf 67627415068747)))))) (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (leaf 62129722662989) (.fork (leaf 139104396091627) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (leaf 139104396091621) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 8855513644349823500462))) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (leaf 16846315699) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 114248139091603012690067514))))) (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926621089889) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3375377))) (.fork (leaf 3408153) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (leaf 3277083) (.fork (leaf 3490079) (leaf 3391779))) (.fork (leaf 3211559) (.fork (leaf 3326247) (leaf 3375401)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3162411) (.fork (leaf 3309867) (leaf 3457327)))) (.fork (.fork (leaf 3178801) (.fork (leaf 3375413) (leaf 3391797))) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3178813)))) (.fork (.fork (leaf 3277117) (.fork (leaf 3350935) (leaf 3522881))) (.fork (leaf 3547567) (.fork (leaf 3211591) (leaf 3342663)))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3490133))) (.fork (leaf 3359063) (.fork (leaf 3408215) (leaf 3490135))))) (.fork (.fork (.fork (leaf 3359067) (.fork (leaf 3391835) (leaf 3318163))) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3457381))) (.fork (leaf 3457383) (.fork (leaf 3539303) (leaf 3391851)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3391859)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3309947) (leaf 3416479)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (.fork (leaf 10604306462) (leaf 11543085063)))) (.fork (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12214919222))) (.fork (leaf 1695751) (.fork (leaf 1695879) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 10201686040))) (.fork (leaf 10604339230) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 1695755))) (.fork (leaf 1695883) (.fork (leaf 14228217940) (leaf 15033524320)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046790270) (.fork (leaf 94567664025616) (leaf 13892714512))) (.fork (leaf 138548129792016) (.fork (leaf 94568200896536) (leaf 13892780056))))) (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 94568603549726) (leaf 13892829214))) (.fork (leaf 138549069316126) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 13892960302) (leaf 138550143057966)))) (.fork (.fork (leaf 13893025846) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (leaf 14228774996) (.fork (leaf 15034081376) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16107823216) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (leaf 16913129596) (.fork (leaf 17047347326) (leaf 125358553464916)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 138553498501216) (leaf 138553766936676))) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.upC 31 1 [30, 27, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 16 1 (by decide))⟩⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 0 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 23 0 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 29 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 29 3 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨(m.bitC 42 0 (by decide)),⟨(m.bitC 42 1 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 1 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨(m.bitC 50 3 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 60 4 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464439812,43759407109,39464570886,43759538183,28589718409225,310099059052554,327691245096971,362875617185804,362876690927629,433245435105294,59379802542097,340889143185426,94568470122515,376077273894932,499222576205845,376077810765846,55572729880,57720213529,57720410138,62015377435,62015639580,57718050845,230921334984735,512428528144416,477242006474785,398961164933269543421546531,58794086437,55033827366,63089512488,63086891049,34536232497912903700523,204530908565548,459650894303277,486039175204910,521223547293743,521227842523184,521223545458737,59867893813,64162861111,55570829369,195736424386618,208930563919931,270505364787260,490441517404221,486042933760062,486042931925055,490440978436160,230925091967041,244119231500354,525628572143683,270509660278852,525630184984645,521231601340486,521231599505479,525629646016584,31947657289,33021399114,31410196555,31409672268,33021464653,31947067470,31946543183,31945494608,33020809297,33020285010,33019236435,26577834068,3664450022650534889795930886230,66311589975,67385331800,65773604953,65772556378,66309427292,67384741981,67383169118,266113224183903,266113223659616,266113222611041,257312835670114,257312834621539,257308539654244,556419732115557,547622564302950,556418657849447,556418657325160,279308438048873,266113759547498,279307900653675,279307899080812,261711418069101,261707123101806,560817778692207,547623101763696,547623101239409,560817241297010,560817240772723,279308974526580,279308974002293,560818852565110,556420268658807,556420268134520,556420267085945,560818315169914,560818314645627,560818313597052,552017925607549,552013630640254,30507002302834934255472677865918593,3723878398533908715133967536262,33945864616760112255113,35421892403824187412620,2476109802223759500190707257485,25962752079892577304352679485509775,309522645737434884140306576,3367337155829698736959615799441,30506011840789485172599468301488274,311907879299243541086212244,23909610725211147210901,2416152727,6174249112,10469216409,36780085403,38390698141,40538181791,44833149089,7248122019,11543089317,37853958311,38390829225,41612054699,45907021997,120960507809966,120959970414767,120959969890480,411265404080305,411265403556018,31289353326164871090355,33650536567599693697204,394124871286943072905269429,33945864629959086248118,191337842970807,200133935993016,186939257491641,481643276636346,226526510551227,235322603573436,222127925072061,516831944216766,503637265715391,2525699939344351588937154498752,2525699939344351588937154597057,101210296515,37635807919851809476805,111947714758,110876397767,473913975381508598435877066,494455678061052546466844876,1911609144309427916660282003662,116243075282,3793203039553154290014651683027,2060145021258005580073207730388,696978715322273208257674721511243397075159,36750364204313750999257,85080409585223917500413821525277937882,302267613945190947773812955,102823137501,116242747614,113023684831,110874038496,101210362081,30551231273664879988967,113021522152,1862087914042038434918423728362,484784271504135513069195500,233350577761484703129800941,3070237586602510439716137668846,37783490022612003590385,2535609512110016986025940717813,2535609513438380717716632735990,37783417958417406103800,470287788290532664729211131,20771653705709708188292620749050111,1938474340153056681989179226570437772316929,470277161668759962972721410,67797605706495997883648211980384342278,3070244840157428127491185905927,111948763402,301056475002715806500065548,37783526058004213338382,2535602259293131203978389131535,295012731672674566863458576,3723878399419406515654096589073,1733320387077744279796490440979,114094805268,307100217846256132972482838,555392668548685884668290331002590109765912,25151356598886822673028004585443611,3070237586602492414317411733789,309521759789234812412006694,30551285380632888611113,24989077542822864908519858592583979,70456386216624323759461067773664432431,115170382128,461828554846790351815905586,3783298311641415349487571767603,30992789678531565930457468298039605,30506011840789780536677421177147703,70457359891139638563532955323616923970,115168022851,4248716608564269051576838656324,116242682181,250276129333741468154302795,2535592582130271265268075729233,30551285376234841641300,2535607095586705433272448356705,3783299521304960605267365433699,25151445798269497118827035401425253,114097164646,30551285376239678165353,3723877189608053071699988222343,101209379208,1911609144309427916661356007853,93545338348606225079748366101851991681522711532023,3723878398533908688737902825977,309522350085045171117789692,30551285345448515604991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 138350466797614942396410714822721213038726986795237248090452101892860910646736387148537550114666130729974612211554660788874863055975185009096925554152271606768338315299207803957256428184684006142308416292719837172987388546445905187323682257010372853079955443055968359194637035781148225747411536204679548142868821899820134031711028925943765701345534019611459815108110153931753241403633390271232190673667708614500284139936252402314583999932705145488025609291601609248130251399421562836913132214356487274069194045368790215022307548875502704569132923157539856239821242574492594011300005947584070503896883068557936685252267039570016299696841043160665983012708208657758453716328886775267522716277331154577298154093987100949701986338443417208719984422292936857758085132989466854167218647377854214724073608561452881746384585393141291801557646732381640206522688802435949116346840352296623881100495078781378585424665269598981318165110822114304539262289955383754444184189596719743832254811532329996159910136857581038492581207855251064734661371665031526627514953819939279179658418897162323158521922202408148294480290672756214269393675384267159999193464293733971696817223881733059611904506888316209108036882155122500133347452024360426970081048622943600802431599589690956610877836094422229077192777245331918035539242751617292327430651237449237753088975838840570113250466646502323500171962397450006201287789333852374922789316239336982991589890943055189527816504499966863497934301440569938862530388394944353694180332404333934294574876033975348327694199191858692914411059171406661350347995531478561231478662378060324943329939233680631130526345082096727722110626664896471031084849630313459033784847397932841071852716038170827281394514760541022418062920044283455844518478700418881978917413103567239264914152521649948338827013079037229836615179170139301853486870711271787683009836180973177190172672770156883465801519354710115242172736153190664028792382590024042944752923591469235435732347828609711082980185109249299283701189700347066722087351511550254197848040921785151468968801841365458430309921287876086411961278737539126104240462098536564285486314386592861723513480337448059997578560720624608413571638673560208534043928925899931912615221597147598064450023534585368344619108283270634769851719768420129680722272814215492512442614614979598490932807032549630707662395194726553833178460082913941874099825148198652127713036275605872652908363723292718797549040089317506683724344493660434363070648379116584253624149473146048667627716953734853217566509885137424971664602404583841762431902606002339119527749227575382113105853110021525142844499634832479089241129332039610835070162382366441368256835135008025896938770722413943580013639431241370451538002778867663260404852330798132767154519775934529309960595956872777299340799910078251163695339459234629506312454963665692351175254325532954273814524617322168043178341490136709303431018842048091523802636894847288011786970919312144342353565337655359846884864841990257893921139484860856853172107305306062191846370571553335196754462456410069701389510513016648761170522330540885609564056749106559954579862477714936550717246083463263764600659833171388789496711312477279282301688484004068752536554925536867999806842023090312452354003383348600663532552105418843081406199869094296879285560002648146498833453054925974651745651987425135910080191348377499682343220466483955557535702334053558324585836171754344330211443702798328288198928379524670905584772045759061376631900485061117501736703138004612021141067269947488390695114824508268298569256173336815248928581739048227705538930212275909666251947945999883970215535670404890519583855754943128565990453886284670522735644680695654592478652763290193520662370908920388521603937981449843328173955075372027222086901719581059611013475725610999192364253186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974740725743914825768682164741,309522350535497500080345642,2535602251470738844645879747116,3080101211478870072072065389189,28558900509164714133691705498047191,3783299521305122776637540635354,3783299521305122741453168022236,115169989341,3733773447659456241663342318308,24015403004544226548948421135438565,3367345621852282965716307153646,2535607095586705459660727423727,28883270503974387380156560709915377,22717170333585490824875045145940722,374776154674522877107835636,3723878398533818651929728488183,302259202175810550217937657,109799772922,309522645737434884140307195,116241765117,30506011840787714231125196656087806,2535607095586795566837647446783,85080896313544063617944993504364598016,305895129976429694563029762,2535534550886718419098844041987,2387028895017181412211581784836,111949288197,84413117695186279659306161701256827654,32470161148251430589193,114096771854,4576057476125528850,2476109802223759500190170059539,32321614270791040504598,37191554706249824998168,374785156793719442012574490,6277847115115664653300059952582725157459502965479211143963,468280382616925646485327670351186534470429,6277862078700446189030833723687214168022258508536315515679,6277862084181568032528373272420398769386629150364170326816,6277820180006622480879902536368875128119889575466298118945,766338759927525437819781166230660825107220502368621346,766340952179981434174158471757909899531749986267435811,766331816322898932927898571386348016768085277294334756,6277820174524876162076278207650184384929584769540050785061,6277772283674250161570828253508755514231733609511832130342,6277862078700446210822862587410381253214197212698132222759,51428123608937181843806093625708472628313501561966104520561448,33945288098829181195049,34535439789602838221610,29517529023204852634411,309522645737445879256585004,309522350517419322648662829,36750112020318482076462,360268454363168795297649455,340925640961069163683058480,360275538129070280194495281,319167042423459685991584562,355439244338615427194229555,233350725623694065024930612,308303831273901288814711605,374785746963422407639733046,3723878398533908715125376586551,236630168396478300677392952305434891064,67796956609947007405797159546214552377,493256788495342665231176506,4120007117861997082942353642300,4278463445251997265129083441981,4090296556919147956344774660927,4090301392622498481251604566849,4209138803052015969734732485443,115168219972,4248752881947676631531862561606,4129886453165805148516367045448,4129915473879630650048376542026,4129915476241102157048018441036,4129915477421837873158001595214,104431194959,475112864947218479671546705,475123491568991181428036435,484794898125908214825685845,489619974782594029768020823,489630601404366731524510553,766333278002964003490544700265128135585469827139375962,766333278002964003490544700265128135441354639063520091,766333278002964003490544700265128135189153059930772316,766333278002964003490544700265129021065214162216817501,766333278002964003490544700265128135333268248006628190,766333278002964003490544700265128135369297045025592159,766333278002964003490544700267547758148158958624707424,766333278002964003490544700265128135225181856949736289,766333278002964003490544700265128135026869541717545826,6277802217054659690681043005378581430315224267980266672996,6277802213400637988411403342391670919905244903317991461733,6277862082353977220460927005614856738342169986034702881638,6277802215593158053350140087174896597598941239528241107815,6277820178179031668812456269563333097075394355951532643176,6277844123421857698325868118735632320656388416342502806377,766333278002964003490544700268756683967773587799413611,6277802213400281116594542184571929686273446966156698850156,30255578934535570723693,34682797512225863111534,93544713895070235278863742216074062602476270785393,93544713895070235278863741005229781604181302711156,37339633152164432024438,3723869934872273547237672063864,6277679482703178689777269275428130167503122408888799204220,1733320387077744306186111587198,3723878398533530386369204687743,766333277378483244247019402827884474024812706643972992,421296175056100065825070868360578912112213880522730543624297517954,2476164203885642158507327034243,421296174614666514959990856415453644915730836825407070714803393415,766318296228415366075223820063244547933976436898403208,2476109802223759500195002422153,3723878398533314149815147074442,308303831273901288814613387,6277847115116021595895653429957666791325645227686477829005,411048357058066173695497103,2535573240645593299669373326225,309522645611320888891642772,27585226001110549700297291700278166,277153449070441320806481346283101098906,2535573237251068093547833758620,2535592580064181894622837904285,291384330143556117121471392,2535534551182082510253644616609,304682365432396758633714594,29856974723800044570495395517993891,309522349868841601067815846,275660470546840765208892327,766334374842908404824515788819957695415703578233672617,37783490024808610927531,309522350535433726526886828,51427657673417325735453298297414736886585088712077833598800814,51428197147771786863056214565397588716250049394055254086390703,37045314008291889779633,295012731672674566862410675,19554580314809042693171859540841398,6277679482703178662550027380378901521685614110431876879292,309522645611320887280112573,2179001774795568621825156584382,34978918342278345528256,13955308070362652726132898336478145,28042438110221288936387,227305653569578170133058500,290167877673881098922628038,207956493658659112690783175,33101942368427631102561061720888265,6277865076971099660530369124368145543537291014680119481296,2535573237251068091348810634194,2535573237251068091346663150548,2535573237251068067156602033110,2535534549115776944826393334745,3451291176552354561784150659141787644178080939830147125018817979618268,2535573237251068093545686471645,461828407020607583086941150,273244834714925284021343199,2080011867345974132072969990744461946950625,24989077562165678022353925388407778,3070244848864273304883368334307,2535592580064145890017490768868,6277790243337075786542078163043908460559288339262183183333,32617663014660034663399,374785156793719442013098985,93547300874077380442434297910889075298653938521067,27599554059083795338221,6277847121327403423879574007306687368995242298877341471728,85080409446566169586263853060223276019,309522350535497504375313396,51428221706615112457852241032083776176101378239217912883057655,6277679482703178662550027218099806771511308102792908248057,2535609513438380717724418380794,3050387024349290319090063021051,3070244839271966386558696985596,6277847120962875442864392279047107417111358055624264258559]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 385410525207081344317095839357071681733330594171741956618501936330898410879296129958323797006139428960535547988744157722280206763587868560821998411875849976055582317482486151587349727929895536755455260783863098895861604117190226637958020525324286022713722879044116952362718168595532756137152305797766513012180368246311357643974374401101742204785762958587393026508579241415720099228815742615922867653469990377878039338696095382465487005724084051755278250164943631904629669894988497879344693430178275278058326635015929876526881457357026106489847396351095891811918563491262837238243239342596552024256661724472189229949111547470910015726695965218091968932759015367949046941537489480076893167552043972070360785152455364298454758711522465860420783097086963127819716476641786492880718924271198941871476245785332279595550795915075859175008388119088229941649806720216245510484307159083272978730366206789195545869700727020545096431158837694015108933940639178907478022587010753684173234376214342767146314073955301331016429022007004618684085083772152779414459966550381563728310711401795104696417072710298346812546616382665195996179910088522465013482135860227056991010947434862383436909111829699084795366194166324798995912344100214064785486298018278151941386160208102585287179284289185215436759355420740972840536364280066686881731837801549137283076162268671655178110123552788303262353127513898413697319843858892592838975836158541084284473827828681903223119475040005408168221343729664041856381121554070546878657752190975852905220204617058545698451148582063471473376900110236962485073493246809705690807318190683575418816706409845078098137443659889934217870447591823757782961309335144652131536587329198792420505177004309276827663114663729336766047526699221971486156656319540467093299978601480826389870925779958822577600063523670377806757287883021525449501862880137963322994429737353844166437585357465639898653724715453419561144672345975091009977891510649169518853115266262580684484246444693072206021608919990076288857272172088220123432550034062267518410108861291322297318536283131586439340301175569513574487412919615244584315907673375398717319840262300544576834822346474988445704818806142230159054230491477443426396272569973634001524971056035128849013742103999002519477070490181975291679344323657995048711423006559633555846946358782706717261962886752766588126314908487700534965820057880857885371405256145298990021580177407048700225877777493708815147021310414206405066950974932329481388188934939658595330495406074628940194517131110385383209719411351822782842974938570734785485440273199154065271413635981439283194518190739682197709483628063270133699356174929162361684629782557860914646642055511625000905985082533659036561301289230105176844509490083472563749130973482278717107487222609941703824745604969883461599144491618737220372112118769542300101995448841950507160491244597892024151567917939944445325299981728799262268769222979792566117898265783536358114387316893635426951725152839440408850000919410374007619688595531947369832226671341002668045671459460369441468219338915161147312595440480588427165375692492509121506009912745951824251397695352898813374029226198981235894363503866266602947067022110393256071114183955141142644129111419310359945905062064142095938204646781799437091411893097948314103231376700240768524611541514565980711428302531948586096597331322662850177190715311170097489829122096814183557364378464847943823386598965255873614554894338443660168358376022780955205779547966002556122645804395489088336428160844961624434571087516109690586847577420169299074643443704199732686226458442677218497576860453200741406)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [766338759793682851015412517966446179584663351115256837,2387033729982914386746694341669,3070166259093691409269766525990,36159095574643086365738,37783490022612004639794,264782501767774641478079542,10385792160306032874741118528525373,30507259758094297918360070739727424,51428270719526714478825851396267347339286548747623577930830913,4090301392622498481252409873478,2386996253282290156061313078346,766340220983305772386174997207081611514847673238033485,6277679482703178662550027218010669044053662649854297773134,2535607094257621028876032185425,454574999820961199659193426,2535609509748077056287077995603,3525789856442185959491767669844,3367328694677325181649181906005,2387033729835088219379450680406,3783298311641415384663353431127,10304335654941447557899518831367258,33831970449157917228006705197618267,253907698650631607918955630976775787612,1881862311311949374133654459492,1862087911680566927916634641511,51428221706615112457863130732845001241068736500493931462923369,2535607095586705494857716995178,6277679482703178662550027380378901521685614110431876879469,309522349994986372710896754,309522350085058365258306676,6277859089198757820243602544822310916979029812345948214390,766340220849457728436188603561708183110471333449176188,309522645611292308568740990,2535592586705766480247299544195,11419359132954649645644166989834870764560848135,227305653569578170133157136,473913974660849086315435281,25962752060549764262578407898846482,10304335691209517672548142758532371,83492836628,309521760077504764539868443,309522350535468914121020701,305895130102515090966091039,302264220266753909519619360,309522350535468915193943329,309513494963272268764452131,10385792160301605530045040577778980,20771574454571847300544948117345574,309522350283243142510417191,309522350427345129734837545,93547390316616960877267542331977583270494029092138,24015492190628864643013307981305132,6277859095046013363744832394292575985095547381722889196851,6277859091757099336641624985294365594287218438853478454581,3050406366572054293003138372919,28272923426401551852883156187274421640888189943052650840268809007588054328,3367314186239072009213235205433,3050406367162404153156858844474,309522350517454507020752189,3525789855851890215112350799168,3451190793341484803953037169618560378887238147686647094229520596735299,9637098279260937556721366514615409526770725183355397215556,9539018564645520669786432304877789739019125879535646676293,9833257708491771330591234934090649102273923790994898294086,9931337423107188217526169143828268890025523094814648833351,9833257708491771330591234934090713182131557946556656522568,9931337423107188217526169143828332969883157250376407061833,9539018564645520669786432304877853818876760035097404904778,3451190793341484803953037169640346426225138723257780525979840662345036,3451190793341484803953037169531448092955477901040023320845368344843597,3451190793341484803953037169640354402566768159159309501066380723819854,2519867467297588818226171184822852848984319079120295683263458122713139617110103375,3451190793341484803953037169618565032077877221391023184580331081700689,3525799527258447132141183702378,24015492194255642137883793501066605,309513494711057495492433265,372361697218184384223155586,642511599809138600658772494793726065513859,411052931922660649335395716,3070215825937757376390993778055,309522350427382523064325513,28272154979053443513983280493693777827290944524403425069468700943436617098,304685909207077049893524876,2179031998088632935745348801933,6277790243337075895436423667508523861277093352052188648846,2535602251470738844645074441615,421296175129585017056527989499595655828815017320912252172970104213,421287938713895720704103325697060385927841562064933220194171884950,2535602251470702782861632607639,3525793483219698919139366245785,51428246148703092847792168131740046049832536878833720477750690,28272154979053443513983280493693783263168427688144837093939024966031971747,51428270719527079854246073157738308858114263923133066197210538,309521760077484979773543852,454574852247034997724976557,1267796893239991584389442704814,3723869934872273547237672097199,3451190793341484803953037169618565696285979299916375135145470279849392,377257187873423221346866332879109590175092172157896224199844675767728567686577,15166183718956130856362584737223061293096375730,377257187873423221346866332879109768581053760402881356485590856954620615529907,231605493588405809266551042790383137109139592532537152446269015850048813209013,23253215633218721919191496574010893943360596982946778212380553657682071369696204232119,37192960029470453765561,696982703330828668123036808334367241246139,309522350427358332196885949,6277856097139887633698369095973879996056768404692776916414,249915310094986767269545695127672755647,2535534550739090423313370879426,28272154979053443513983280493693783269150359267849011541722091700772607427,1911609144309572031849968473540,154206675261193696308501428277889603013,2297839181240535336194228262344,147559724025512351499067132704340121034,33797804220431612351947,290167877674017455007471053,231612230191617394968173077259361454583552439607620769450062158167810766149073,2109692848188682590625582421459,6277847120231277195881396818653923744458030034135392064980,6277865082452845837780516579014195649233325355736294102485,2505816732108964670865521415642,6277859095045790094952001121926088052442378898726198842848,3783299521305122776650426029538,304685908162022014688335332,299840464822401258619278822,28041933645486076696040,421296174614666516056384780476940088453564055334155228849129264618,18823957992635425298685299568186869,51427902896640336934139400017500874137766244093821247355753977,2535592585820304712929216009722,51428221535984796031827707865788905299917636251397315594950141,3451292815829389425379749628546218695469218425489031976181610503869951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 105985089446733896319233676577496895747078889646984660534225585081300020445928372690251550536982109044775251331663606412689066113315011906361999858754860255556398624653256459527752600585415482133099353296996154810646527053064361891806682365525369341990060786451114538935920616266900051313281946921565698814078627706050750100479954981882853263877311269670775656245721505002100193927623462285172699220210378662561563302683303181925038892201292043486242693723268552783657572142387029640684166164882601406187946088264810282929179850951189036505760431057977755660960265543473051829190227904151261567981683644029506873175445808113576909657299104675695241150148269670546830490850879865851565230596355483489603050515436337516520811520916602020997638396300892419114676925748896219328546550646304438772081988349224662705944460452651061346813420801240356960132902663412632052751502338119842402676682493569763430419917167713256124644372527703887174209137241971994369559878124181592619892761987139929047042978377572611244947512944668799299949576283734917302011613719543312823229004968254810807996755353536250043251060542581559320963723602588250473207486976547886174195464228809774912630565024579379318535783386648653563293119071127677676690052767665482579795856799970854867949102515907279990819201748750903679568338209988505124169954179143741556408706925705660393082901511563149847748640077393087664388554216107248356141989127373677281587689425044931563990571280425562287617779789389210462971441415844570558794103735483623606541871778056811834548127977870770323284680469560258387772869669636670980481840825701266358211537117881735949363168642596824149840377755004743523736040131021673275012090301172461543080383460505956833973555807421222001131951124749883899028098104255033754985992197632839606755114272473275469270639766543613602292022275711463420599399440985996238369112900977472786196335964666547640069016095345396383401106653042427068453834854982442734376455241413800485635226484606772428062044448526789351469216283757895268900634115661658621767957619000629778922134905238352859095747555710139051427919084643207601764334972430926388063618941814435042811157352262954225903736674427592940923981638268884168546990504732010728380829748498399009130688902478804285170258945371460281550661847785754861068910685966996855236250008591045684785585839421248340522088835460022243671307669143952682287060067937650794401322034206963193070648248698126423029585202458423722476961015469984116567783484225355579962094193493163378678889588540452830562927401667262960081631928732658151453548136264922896277175073325345822866067072386885047089923570252352965080116836046713667648962463468279878769826686882600265852469099902634269181186215005284399220594557146478852544331883863904786148519033514656888421713442953442648815201164161531192728326191269420481348888058103721276581780625833093104333245993290339738153907739263913866379264036799884366811278168810302349540137389147679476317429529836822177480435730152548067819452932436592264361371033426622318597678787890788251501513198329574981389905897015758136685964062274109518252128583965681677188106708934063322893659600658097431147928294063958597088582298651728975382106610297188680331530497290927499016229445396573452443588333072358069529431668152092550309530078761472528298532586241609438478168127530388557418538444994001493573268581401387484334761589840908769682990932584568823366510643129974849384772941489732639822443892170494549091697916164334599241727600659462325452755975644688232188768307720619396554703842)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [421297379548471514544241334526495620120770985257898154209404392973,309522350535479910310221326,766340221518327633903636953066636078594166622107604509,766340952447857157932191965211694100057993175687894571,51428246235515924863642939938979980003356347773345068521756204,51428246235504597958317455816857886555082326978333229838636589,76740315904967890769306413286409849705723069106906757271623216,308313423580819617781552689,309522350373271147880814131,766340220626297825962412076937316914796865411706394183,3451292827881547365947104813714445389175800404616379685221624924477003,51428221688650699707184667245744981369032997648572937433126480,170161548911316812736550649154353108562,16876995224698504949186386939385427,766334374842892071270903583773711453182345274226775637,2179039251644037018878028158559,37634745028551598249569,6277772272711649689867850048697057377708471120078086477417,80425433767252653926292993715573757570,114321883860980586859363558275951433408,18824057038719933631408865756583658,421299991901787041289680935542068732846089006989039581970883286830,302264220266753917572781886,11419206686454269065211326472191126703227410350,2179031998089119331102979889071,51428221643749350769525735079058514156972669613236724050565041,10385792145795528748373012304926642,766340221161624605072651447421093852797411757376542647,1897312203476220389511586068946100681018437991592392230212614920457705834162624467,1742360045062593073081029545318426418223060,13884958791900537239776160503689021610032959101670160158349497346961542321482732341339444007278591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9086094902283976074313724527243522450043908911170722494287640552435703746423098268917472747574695784123758653345903238413909041394138746452891086724906997330920451830262655702851725347360386526920719148069774639881480415786474118926125768378243075063927199049316666290954662242608723528446543424875172023449546259672115529306869996906503815630051445163540271654406344971389344089075277940682902891260609826433226924490187140911849964010019497096289746866945038730903783420579169334887462912008159722757753537812838144075622627190228443056123746377600922992426350689767451893382353795901911440439024411623072634373619605065443367500011039905254557574030589512156359841666608388383215970541383320838287563051382603159085890513577088155585973554447721387831777469517478718407105540065022434930336073952352107944897740240195355381375337280769655870985761936101318238108899732162026940534941786828690396298453890780831498438726628619491162162026662062632968021823028066297729379129645404560897909637719721495588386603963322150518687000903273609299768558356615992532851922404524404578612059457518769588277158310184019002199480737589954724971323219395109667041319973852324429045020111246649685954797877459514604628030120330041808382564944619847688281404566169853657662545127547142499445681618115446078476680745367637408343853771005706883629311122746217777320112458339318406891088306644192553137295999607371116089605406287283918531012993139256187504605634690760137434202153168257623041861139279852142738006928451000522639878613804544192430856153337354447124391300115096735050354142654543058218126579635753013200709229858129601386124985842955091710082111888048872496188633372476426073202508563446596213847430791238867374071497991123649779464198471508605611026514241214376970085416033889142913107495695528741030202563632863687531499650500518342037997844764165601545215624854217484338139717046575008699313241331553604401930849779034030267452891002491179908503500610622556962571618289691660125201308338389739288596771198153539986757005301439087881729881354264037468071976158720991687631617324286776977578047302413869095530583582527778868742993515333137187169897364745864996217007543231448583604603465342543139368908442010030587783904033530344496189400674221804766422295593648031477831629314492658680848413295841811751949090119607289055609714255434268283269604458022415471693654358670092922573274819367522649794762033308911295755976080213186711097988947115922848792643107613127289604694795964489389088286369193734116971388741805899776243651308090494399916885016919609226347153882502021941368774232275550984967454336772803194305053581333987107588170201721677704124270628623977728570697443391566581044881492367936980462880031958901208555881662999691700508464312997077894629180647306115465721578038926366071507353811594522156879981770037464605732464573211165218904211944970212685530604672827437681058513976213500980442870515964682011136041271948448168592636770228997438476966724368093082694018972957112337073926329945)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609505025620501427032954947,421287938640317969232548493523114071845039132459871063925067225157,3090490883059083029274131895050188895770026185380459798976062068578478513422768263,2535609505025620501427032955275,23193337325738853303405234459108771924906693423875830703396331293638909255951997868442,51427608537768084077813130648577022993389049338121890060179905,20771297117316535415689937201535426,28272977298566615522771587197194211899921048940890560578883424817088174565,8544987128026370110279116691228578997109181692619254725671518925372475844214062281935947902097919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 397059548058786389375057463418497295884624859843877312924754849518683290504954357243302962218445574879269535155375216878682628522709093414940661409817943818213200147708667190830010916542541693340627585697089590388720422417010822308606161453505598471411589249921777453719604340063876375701299835478069785320707701298568000558383697405202069362019040132961859790403710322057269559853401524393197342442849621016725154442560779716471733650272753214944502863318551919128187278092870670279122024755707422527742731074621730578612225531850366837366671925270779069712105710213038084417689027343768759403962644310943771872234260537298503212648356655447144558509083707813345114813231216802520363343802404779061853024247198841378797997854428861089506041498757686842152598954080036611508894359954105545665190239507573361617423026053550537173612809666448337741241575362623098406328902487732474986147459137336501062978281569368687464385962203146386664311054534134025299468909482635281491413210338095441928534442832058459544384636556052176843160427289853654906288652389233146217795356303674028988610165054307018721699516056322521782778463430553440671947724296234882249470768342659740988116790928763323182472841278027679875885109216172200270906630914634131158556394635540631641497772058175426384881633300960761388168328554864934821658339469725398545180755909272756337684779895690678563670950877475924113482702092993601389948604346021621835344687160442378045465718888268001978847405214713565403500515452568816324947108437612589119559153179303072174236756799941902119352007270476545358275865098099142247186355715219435992861060645860301222747064179444714659311737719667646282949847571872309468470255298397335046733116577780181816079366394646445351770630341378404744265286723383862707672880894141785887584441819048899730431807804938390470560346400388886030936223033845690470846564746855009521735912748460071397384592147591624376123922226057352668704089490198166742062181558916783083850894121575670763412989108194711470271154477102744775683438951269588416301888958722005398766359076744111713525264367782860304320102876701574848670545752743748127164200252578496517210045301307191069722497018660751136591179429117982912583941726227541908360149999644416748755235553242092665095324468188168939577086758772254786636376539285937053983601464337512520739982002020990279382797025826719645690801988564747498135427557747534260701422162188982474497219343675688571368528076364292479115431196666660157996195052049489508354124458702917930512616001737698779966591509849382062695013482516868569302044561824223906187830409788487602961258595162311729958730945540584593402271927461193379806155910052540454672070451009249860584078191161529121231170076654073334582899199370484570852449369068144317)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [304684728399063645894777735,1393964737909503130571207216195599351552907,1393924860582802219288297202081984910072718,1393924860745111029436593375200634920639375,6277808190575888734137968146983977904096490330713432136594,6277808190575888734137968146983977903063166417811036052371,6277679483068777150122776224231808586711273060673248435092,11419032457894315780416985120411654980246051733,11419032457894315859657237778315854403595541398,93546854799279725162201240460072249661538098879383,1393924860745111029436593375200634920639386,1393924860745111029436593375200634920639387,1393924860582802228961179498524915071851420,11419032457894315780407310466795435409739750302,11419032457894315839845361446471311488510729119,11419032457894315800228861452256197895330864032,1393964737909503130571207216195599351552929,11419032457894315780407311057235360956521257890,1393964737909503130571207216195599351552931,11419032457894315780416984234535593877960006564,766318296273044085708265567511566363233269209890167717,93546854799281719409892620253603345800987374132134,93546855033397981693491960489771277221301067324329,93546141175435366429952099574427523929130493418410,6277823172064020616790883657189518020991689160976032471979,51428148119887465809096249068924753282704653063028388914404271,1393924860582802219288001982119211519318960,93547211611203566671867099909222804367711189474225,93547211611204895981042056558637625645042798828466,11419135907721949510007297541331942820055227319,421287938640317969232548482619451142752418369509061454382915263416,6277823160737382927476386041110961778137635149912074492858,93546676589341384190136395551556917742854095641535,4248752881947676631532667870149,11419370059209261825011611803010823661561453511,11419032459888563551037030866618078489803627465,93544713895070234873146224290291341576637674560458,2476144861367694263810945620939,766325604004238192207675970187493626082544245653511117,307104351286267039396535246,93546542724971191832341882356583024295271892130774,28272154979053443513983280493515290167358824570132176597403004497591180248,93544713895070234873146224290291503706224259898329,93546855038859115401001651160615048681012474551259,93547390294870791353053682458289942055239881726943,302259497341767511475592164,11419288354222330090438929133156133824865115115,93547211872565015671897224599318549255140716977146,2535534550739288597090406407163,11419337368175933490790633606779983126766951420,25151356591633120091309050243619838,11419032457894315780407312089946628176527236095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4182916952579020950134445019791090186255712635235032247335921454977591989833847825711381774376238106027487792627843526157684558091318572659535159739630826065895780655241352517557925330030414415518092182817821257515881642183706872676723003128573566790713762883416578231889186858676104173426474199935181606846556345925991767023067442547805770444331452630353283269046828629865042353582761938886954387920308612212530150610270058150839927381653762256121487248372793343553426231703736362921595601091965681201055837347470755114271983431663933214473030690055730513340575060357178163474234183142109615376089462027375032859547768618705035701752645768511758668831995340213645502303769541596649788067820988742752625577980995641816585571058241675467784417414944539046923825348349514187228102997735089559979890344832717145333696184186475333025174375136045602219775630760551022630414991891316369610040135555474615404506467961750314388424813374884905578187416767459287886180471429000821947960511304704862923541283707720191296937672367144868994621383620888421337629820495044614927482406911098971938659301767303421816849531260795810721363527122679872043324870972630707832866882301586036014129600082366249193174043369844992273134561792883816860986439559472987853820032804868658306785221341604730035262300228212083415447877595768431358682845916766403807202383319864009543189806703891555751755755696429223875929511666306960268106121723632675230308346851440614104007318071295859519031170528655020467522316039190350703028873096084988486215090759466290592323030921528973847196805112796663622022433711402235902047907414884084498731163530355236443145581598294027598744824710559018921596943681283576896422964501994205209113416939862421894145354665971296568641184831754005065470808153600523035813981154881652915863063556524816921341326468503365314706890189492104898872441733674466091861795399657096679067542483328824888792919108090322831669826622876234424781409195131034894577867397498044213020243292284946434457265434432522678688918767392986766515073394458721884959188504214230777268827521368305377070662104150809636725165802529328865985257554049156416040933007154063402575754723700320624235030988625194070524433563029653875697459292136819211692041859290068611419804834064835615155595632396679171027143031499598091722147449310416263447086795385758102763880838222642953208436935605793852170668020797339977882025878468648720501254621783559823282651771487088921529590192424275438948578484720608901718052771239982309388770312384797198868397184361560262631524956478131913582989653876279538482474896423667112325412547098168166800785605544919889336262406115688839856440911961052709173468318031400592586962218923625764607508565100125699304531679245550703500228136280639369235070079922977612225301356603459369114441441338160741170802845618007132786224598989351653322984267517872931204001882182318014047717162728916460596376999100084450736953645983195563064763186746405558909061285912867503287510689059910973882341354244621009261136056724607709095262806584692215792736110901647695886055316499723031182712597669380280438360814649508)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170156843332861599034179865667177946381]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 270 s6 7168 (Replay.Compact.unpack 270 7168 212509752501014768316391729462562284063053665772993354004138915439303944267146584220421177527528350947156424762884788766449032820242455579681957001196692765534261197699446544273926876011673171515423246915948774483792428758421709259958954383549328221440930098163572328922207952697815440267518781333463154197176866854944370069725424521854591246537280889851728332694531491577943883362568153821869669853802932509150888257004020697443056254679691838126682546565061891616193054109432431544204676293948077673865061772496792343547018414206804693218356731658474640112195260110527719368883298704573522626547480359176252303741848623157621104846930813309447704881419147374566783504319078672205430705144747142491530403881861788039837368042137427183884400299750817416879855537980839633165730855460375173402166213267733355529331382867938099841425809242353790491886810714651469645989189496379312709257891282532915643397370587215836153554028804032253028744586582526171439111274367266197181948385519713804126952357068011472838737629659822890530841720489244635726370263695107532381189130484997733786787971458516218542635240589314903368140041177842315458273796610611993271856657010480367216925096979570415185913118188790378475767065178152547111679813777525168931968578285176183631272682182998743157399975467837967148817230838542114353776652590083012484160823937963595753114496453664417622913204148846071454761452379882974579383864751876927504012213549292358561527176672154141432293363474252803052672080773371477326136055081151860614275316931084856921640029099561193438481647099003573372319711001928741071173314412780767837845177979296470931888471027055638501081761529096267145559333247373668713100483626911524079792297937406935995461761295322156599957698028911636358262654)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436327478639327092728354789952634391292692879840019814023168 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))) 7437
  rw [show get s7 7437 = 115792089237316195436327478639327092728354789952634391292692879840019814023168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436327478639327092728354789952634391292692879840019814023168 : Nat).testBit i → i=44 ∨ i=53 ∨ i=124 ∨ i=157 ∨ i=169 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436327478639327092728354789952634391292692879840019814023168 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436327478639327092728354789952634391292692879840019814023168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436327478639327092728354789952634391292692879840019814023168 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=124 ∨ i.val=157 ∨ i.val=169 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
