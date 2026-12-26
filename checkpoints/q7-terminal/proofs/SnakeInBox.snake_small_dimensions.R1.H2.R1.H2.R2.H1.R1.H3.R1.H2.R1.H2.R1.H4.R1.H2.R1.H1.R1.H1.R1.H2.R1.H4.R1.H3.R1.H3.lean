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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136196747268) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 95118293049477)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 45631141994499) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416425328771) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))))) (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (.fork (leaf 117108525670533) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 30238247673875) (leaf 30238650343447)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (leaf 31337759301641))) (.fork (.fork (leaf 48932092846103) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (.fork (leaf 8043618172539877081226) (leaf 1286173)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914386137229) (leaf 121508719730837)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (.fork (leaf 122608365592731) (leaf 122608365592719)))))) (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 123705863954589))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 54428308889603))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 30239321546787)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 26940786663461) (leaf 57727112241189))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128105521160359)) (.fork (leaf 101716705222821) (.fork (leaf 101716168319113) (leaf 128105521160357)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 130303739125901)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026049810471))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751783081) (.fork (leaf 132503030849705) (leaf 132504104607919)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451)))))) (.fork (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 1548349) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860061) (leaf 68723570810909)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551768223) (leaf 9371806279240076607646)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 106115691389105) (leaf 106115691389089))) (.fork (.fork (leaf 106115691323553) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))) (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 125908377215173) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933166964805) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 59928820162635) (leaf 59929625469003))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 130305886871749)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (.fork (leaf 53331750363153) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 46734814781461) (.fork (leaf 51133264076821) (leaf 51132995510293)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))))) (.fork (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977949)) (.fork (leaf 121510733455517) (.fork (leaf 123709890928797) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010329689)) (.fork (leaf 53332555800609) (leaf 70925010313297))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 123709890961617) (leaf 123709622460577)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))))) (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 1876069)) (.fork (leaf 55531981545509) (leaf 59930430971973))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307766132933)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 138004750229707)))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107217)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))) (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345)))))) (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3326217)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3391763)) (.fork (leaf 3178773) (leaf 3277077)))) (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3473695))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178789) (.fork (leaf 3326245) (leaf 3211559))))) (.fork (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3408169))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3408175)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3457357) (leaf 3277139)) (.fork (leaf 3342675) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3359063)) (.fork (leaf 3178841) (leaf 3539291))) (.fork (.fork (leaf 3277149) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3309923) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3178857) (leaf 3309929))) (.fork (.fork (leaf 3457387) (leaf 3309933)) (.fork (leaf 3211631) (.fork (leaf 3285391) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3391859) (leaf 3424627)) (.fork (leaf 3539315) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1105931)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695755) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (.fork (leaf 102265185058846) (leaf 10603847710)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 139649520484396)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139650191573046) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 139650460008506))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 33, 9] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [45, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 1 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 40 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395605507,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,28589718409229,81366276542478,81367350284303,81369497767952,151742536912913,310099059052562,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,50583172648986,59379265671195,182524567982108,59379802542109,332092513292318,340888606314527,340889143185440,393665701318689,464035519238178,85771840229411,94567933251620,217713235562533,94568470122534,367281180872743,376077273894952,499222576205865,376077810765866,393671070552107,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,195732667797562,230919187501115,230921334984764,230917037920317,459649822396478,477242008440895,442056560644161,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,58794152014,63089512527,63086891088,34536232497912903700562,239715280654419,239718501879892,459650896138325,486040249208918,521224621297751,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,408630210234900743977504877,208931102888046,195736424386671,208930563919984,477245766996081,490440443531378,477245765030003,490439906529396,490439904563317,208932176760950,204533591281783,208931639627896,208931637792889,490441517404282,486042931925115,490440980271228,490440978436221,481642737930366,427975384820241810414702719,244119770468480,230925091967105,244119231500418,512434434576515,525629111111812,512434432610437,525628572143750,244120844341383,239722258862216,244120305373321,525630184984714,552018464051339,521231599505548,552019000922253,525629646016654,516831405510799,552017925083280,31947657361,33021399186,31409672339,31408623764,33021464725,31947067542,31946543255,31945494680,33020809369,33020285082,33019236507,26577834140,26576785565,22281818270,3664450022650534889795930886303,66311590048,67385331873,65774129314,65773605027,65772556452,67385397413,66311000230,66310475943,66309427368,67384742057,67384217770,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,547622564303036,538822176313533,279308438048958,266113761120447,266113760596160,266113759547585,279307900129474,279307899080899,261711418069188,261707123101893,560817778692294,547623101763783,547623101239496,560817241297097,560817240772810,279309511921867,274910928015564,274910927491277,274910926442702,279308972953807,270508584964304,270504289997009,560818852565202,560818315170003,560818314645716,3723878398533908715133967536342,290175846307156131593326808,33945864616760112255195,33946116849130403926238,35421892403824187412705,374793864665728548109258981,295012731564574974149791975,27451673835331179581674,33588581533914097254983533853282543,311907879299243541086212337,23909610725211147210994,2416152820,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,120960507810063,129756600832272,116561923903761,116561923379474,129757137703187,120959970414868,120959969890581,129756063437078,129756062912791,33650536567599693697305,394124871286943072905269530,33945864629959086248219,191337842970908,200133935993117,186939257491742,472847183614239,481643276636448,468448598135073,481642737668386,226526510551331,235322603573540,222127925072165,508035851194662,516831944216871,503637265715496,516832481087785,101210296619,2476167837747515523381427867948,110874169645,37635807919851809476913,93181881081063554290827707446968378520659747344692,111947714869,111947911478,102821105975,110876397880,295010370093067964573847865,295012141304800008190693690,473913975381508598435877179,494455678061052546466844989,2297839181240535331792960917822,2535534551182010454857556201791,2416735834053376898483818205504,22068380863841420033864592079065409,2367220645020199975997378335042,295012731600610359648588100,4100197654363700845708936089925,2476177510334592010144664064326,2436553755900015486631912182087,113021456712,1911606725867474862646328332619,301056917940763964056211789,3050464403865959057973161627982,24989077512599129068293972283920719,2416744296976998214624686018897,696978715322273208257674721511243397075284,85080409585215455019622469322819801432,36750364204313750999386,85080409585223917500413821525277938011,278084965896596592349352285,291386101679666085457367391,102823137633,116242747749,30830500685095895032031022117589351,102286266728,113023684969,102284235114,110874038635,101210362220,2476152119350389037211321176429,30550979072081988686192,1709784646780773366659653855012440492937587,113021522292,3773388737842498116878146539893,83086161844304760700203810415336296823,478750269027835068952154488,484784271504135513069195642,3723878398533872666537954611579,102285480317,696981374102783342633197795423551758406015,3819501137640591745,3070237586602510439716137668994,2535602256784031652815299187078,2535592580064181918814509732231,101211738505,2535609512110016986025940717965,2535602251470738818255721337230,113022505359,2535609513438380717716632736144,37783417958417406103955,307095643360032216690594196,28485177916384302305685,3783299521305122794240196153750,8600633083084024076584563507335579,28485177916393698759070,2535592580064073812629827588512,105505984932,20771653705709708188292620749050279,32616671994013257273768,470277161668759962972721577,67797605706495997883648211980384342445,3070244840157428127491185906094,2535602259293131225968621687216,233348806820012627285971377,37783417958408813056434,37783417852834490388915,233350873089307347243700661,309522645683402684265075126,20771653687573164220604610439745976,2535534551181848309879687385529,85080896402656397139494066357909393853,2535602258555153365631918969278,3723877189608053071708579172800,309521760077451992008266179,170161387157184808187556202357419348424,102823268809,461828407236833154376339915,3763492480381354750471275680206,10304702164991478401066422056653263,111948763600,94768894417,301056475002715806500065747,4120019211105230444883934450132,3050424501049752422387882791383,37783526058004213338585,3773395998924588214412358717916,111950074333,4129922732009881355041239863774,3793203041324257920268678074847,102284038624,3773381483992414502928971338209,3783299521305122734857978089955,2535602259293131203978389131750,2535534548968130914852006564327,25151445801896717317554086385226216,3525797111177821447951515521513,4169529558678970041954773570027,83493556716,9817300338970708342938067867996655,114095002096,102820712946,102820975092,3080149578991026791500423827957,696982703330798930958198791397331092312566,3723878399419406515654096589303,10385831768338971542009828030419449,3050428136091370625695795515898,37783526084398935413244,10304078169458791172989369094705661,3763492480381408740881655828990,302266581756288516842918399]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 51229874794250536764975254981573432639486967103795452634312894168942738613274075050652479619561571795531601279357071125784248537776671273544198706542752924283949881505174564245238590119043879793527542851499100926146316571778239363121840106118711909113329471255096366538415239295377396961918280151919947639615187494621545122358769496162868706152177652817303391094855316076907610663909961896341810376898793428649723703160573651294788468822360686644400557531523277671955907568044052862017286141930445053740492252144332888415387653674597990094628965406687114538702208867847760370310489050294164579973069486404289271001849344248218452041946715523001197558242803916033226588932396226508937306408689830592775366690965320085598187655304635497336874501838260338684768923641296537670392652018580373789889783175685436470382602955212404695530110500840954323502528877474572827766983523467296615346140796165550089271505732637572694510575997949251894141378077498847361450801942328901158280246249045783538749636878509760938608462288083351222019351213352735920221084038189356324739858342412318272495452977163607362322502095716868571629901133108597407471357734969490475078252793534622854545118459542709225645223737932006485574167354944700140682833084568675888429928109406613436479227230676569913333344568179328343775954576796170647646667044472477563297821581534607235701723924973678136336363960203465490475983360558796777590578846566755921476611502901880247485598937720765676867490785291802170663168233310289875415773030077673588303785730627726097518667089463222812300843903991678652436616703413181952645586846302832207129320431440549364529023683164341940426394978671197634180668040971382302226588204567108135929236805707674750312142356883192405677031188124566136630724835240185385311652661683886338274740058785649093954917898459557816090871491561004664256186567413083944699128368386808155049327404368798553635510540704775454566487337825084301172822828254044922055495109042550863388521969864325136935614455381116437711521799177446124991623681833617374731795280543056828918314346567808871245975354965581909768228160159467312499070914169035792866009808134370305771655374157290274414828349196109604603774869215093350618994763411679277753575408275483993199194193173151172700555302458111873989682182991942645079881355529049702924960140782365682574884263030803225966326460437015829818487802853590021393964083277094312067095542858904026926963748559505204793088046149254091909597108866659249216004031150422963757694056663383809012438770790712903717702683634247173618193754455892148946666870929202596907820715406639749070449054209131793520289075065699882296841316601432658435993563353195911962666587880361540255017825924692099822699053575418523032455088758033399637655068853526063318341170248674926856462792130315589606481179584423899712133013377742282357388921817342129123767543852909922526807285559942532911422858067634199549845987856512901289046758352994789213044111709713923109663134065582963776034770859767691286801519833702363047369200233908478329079650615926214824605413606380980129719574858301968176310110296914035309449284179526934563781061674806242072050197661282281606500888289802129558152839334868270924559122746131363980013959225727717393760891371847494501425758461361957324054858071346473165786246373072413101448101960814587103019122456877768565207620830435089510302687516763775116117963971066171011279417151946058359273013457662968278886346734673861625679689199783714123612134046848235454816402643390720930094025142475799082265083261032489873158354333774680495928492643971469491609614528967229402643541358589509609733338630969583108479159916332874141542090184932454032912135029903736066836961541445204581062083011471735284764574406035474926530634607295777724154009383352057430273819436062647960391779102307851759546746307350853230299867926163290873565376758852054739685724667962111713829640840773733716762138656243107012922478641244329661736982187307318795813228950302682792283562289846583645161879429830675233105906576329954434693186390097623270058737031431400043681177160529124620522620951231382177909023265229495160499116881186629740126716333443809889999529735294677670095782323405019091534467223732824488355128469594187666729544632788585598698774506790776635169497487957863821688778115085357959561461662235361742908071763529922508654855172064844801323827202)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781915305984538622387294720,309522645593277903078920707,555392668548685884668290331002590109766149,23203690671332491853376231406244360,101212262921,25151356598886822673028004585443850,3070237586602492414317411734028,309521759789234812412006928,3723878398533908730519077163538,30551285380632888611347,28558900509164714133691707377095188,25151356598886822673028006196384277,37783526084399740719638,4120019211105230444888229417495,301058836456188620449813017,24989077542822864908519858592584218,70456386216624323759461067773664432670,30506011840789780536712606355067423,372358007887384040822149665,2535602259293131199580342620706,115170382371,461828554846790351815905829,4549820300882864086125389451255992195477541414,59818018515166774244110451217749119530,30992789678531565930422283925426731,3783298311641415349487571767852,30992789678531565930457468298039854,30506011840789780536677421177147952,4129908215306549972306515071537,479948568225676996370371123,70452816175774495827795735522111001144,114741616916614465504853168477511819004349599355473,479958604479581744309408339,70457359891139638563532955323616924246,115168023127,4248716608564269051576838656600,30830520495764186410572067213316700,116242682468,85080734143412216007620653001469497981,3080135061992547499192057729662,16795746725904468094788148013994755,3773381483992360453135567295236,30506011840789780536677421982454544,1938453072505124126963317885607733932200721,11419293808045283613409042361835770679425110802,696982703574227489305465605738508566008597,1911609144309572047243131654934,461828407164757958756635419,30506011848043778176258149627237160,3783299521304960605267365434154,25151445798269497118827035401425708,114097165101,3733780710070000138491606799150,3729380746179875631,253228318989209752806616308309103350582,2535602259293131190784249074487,233350430241601706659713848,195868859424670205243167545,170159196379609149421331482699291726651,3723877189608053071699988222780,101209379645,2535569612687524721683841454911,1911609144309427916661356008256,261155133526676654000935747,3723878398533908723922275439438,3723878398533908688737902826320,268405146651490075718423377,116242879314,30551285345448515605333,93545338348605560465750473643915557792391080842172,2535602251470738844645879747576,3070244839271966393151471260667,2535602251470738844641315820541,258736986649468025536975870,1146472045634511560152744874298973003257581565658928127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 99044886039254836926325414854259775343311628637286591868642656999632898346367012405220798105428548657831986534217064548897815359407152502402695413424177868027572768179200806882071623590158664724530274601864327187823259309929465308289857164943315386049760584483566736980723759287881930062632275698809453307120041664147708603290215495429444444521765975482851000569636676581354853145417617654041590497153780053548035110924576068625018029692173061388861086310066126184945317680297025295039333144722825778839206847311402091475228668450013973256465453686999183298367889413270767862467308627946742636383116699808789557097496379348354832840316474964998359044902237985366039799122693057856010760321931242184632406922476541234377909481969401611926284963757310062851792677383308999060929678351136964504872216131199810191724067869262877385272494698657362609805429957728118025920545333533371748361315415040401040204875488994323677770468071692346231002437543349847374008902499556565513463605121831278235236290739279080730988892071525229675689204209407663700094076066925061926816505501141949930444106945180929681547184134792380827273140767574558830922704091453245814354523148795026393734421115738140637247763284409098060043463994573313558932266595059644853575122323136279752547240742276275726927098429184965987737394958637057086305920798111277729391510784495315812683176175288937411863392448148631465350742886646291380778415756309181832878002685532619936365052355729799738288335073740009042377550694731221740048492298060509999786005640784629552501725655262319945744252516169746702331705424262682059797691087687749949883425200899251194277247238874792899917849246182991368444555313283523184772648158463553302135808902341214578875015564718679250153774576762102570669651818112615339062716314122842398761997202042966187905277366463269778179769068972713404176176179440306919707079358242110416106459661112432946072356892183407211751968544004441929771148202503209546921224903242439749944541697104813369058790212821332158817969004938414013297362602325931308254920431517492966562256611820618362701447932490444516493952539850993761033295638505222070632539989371893194438176939856723152317214440291082791070012303203892268873918489704187003176601134329662847408665658678751402251230273614156107307182407251528610770829546583315481556750460027415573372414055003787733158163888992036518780154911804937709264402438015125756368153929883871807510151069697974583597647512242516741316160243901331992942586119877838880392951968366812421543074419937853881871039566118814857141020077312971300490735688691110569495312589864635560903375327807948109168637825377189331170786640183316711729910221114045689323390596894725708920438792753131347904347479889152720803821960797804570786899645193653452891957051406577048261405628666637626917368796812275739538759151894011052060615701951211205153429838062184383477155236948455289078867331609430621018840063656098290456650015560757821839487202101951267238968781317638420775563453561556801464820589915778373400699191977612370255406976440243373118714197617615188915248890306135221648481805245934077446)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522055369566930322854912,3763492480676610742045980365825,3080101211478870072072065389570,28558900509164714133691705498047501,3783299521305122776637540635664,3783299521305122741453168022563,115169989668,3773381488715303467134850044966,696981374102783336583550534367036677166160,5709671416650001142840271284790201343992960082,28558900509164714133691707108660307,3733773447659456241663342318676,30506011840789780536677421714019564,1911609144309572047242594391277,85080734083956028483959120700346537202,3367345621852282965716307154169,13827757944633161430636732442040208958226634093,1393934165665590173985816145593212733887862,3763604910925408868345191470456,22717170333585490824875045145941369,162184964378319173067663356096038966650,3763492480381408776077034001787,374776154674522877107836285,3723878398533818651929728488835,114094019972,110873253253,571742174032912832430850755511723606807942,241814238730091270764696967,109799773576,25151356598887265412911167240443273,372366714822651027402134922,3793181271361012626553895589259,116241765772,5397335743342004957008384139956039195459458445,3070273863969513885511768937872,356648170878889568489379219,67797605706496000835523644320311874964,571731539559820266956078559138598772413845,2535534550886718419098844042646,3819512132756870551,34831632655246777521561,2387028895017181412211581785498,3050424501049698372594478257564,6277847114750646055889846261392213163835516809094528112031,696981373615926283982748220930853237167521,111949288866,374784861591768861665695140,454574557099129818909021607,3624823851101936661010415195560,2347400303698572666690706478506,287123632921345234632269049637967238573,84413117695186279659306161701256828334,10385851611652834860714722671236533,489630011036498777707058615,3466348180898822679940456748473,3723878399124258614864468776380,3783299521305122770042350179773,70456386216624325530816945786311742913,9317956058027188911068416241286539404453251273538647954885,32470161148251430589895,301057951030489675896198601,454574999821002989960435148,275660471844029208750069197,275668146031837441188992463,2179007819572186580172700784080,116241962449,3763492480381354750475570648530,114096772563,23909826915584906827221,4576057476125529559,127895220419994674564521869248765150071068923041240,30507002266568192810809319411684826,33649779844097590302172,35420667275173707650526,36601258895891119216096,26861378024972473800162,23909718829193849738724,33059484033738884519398,288967363785980987213878760,3793203041324257920268679124457,23909772878986988361194,32321614270791040505324,3783299521305050712447506159085,307094610216265481500694000,224887063195659512342091249,295009337021325854984934898,34240472037204135482868,270826244341085788651361781,3773395996563116707419159270902,37486702611429177890296,436437274973455094019986937,470287197922664710911759867,459410703171527897864082941,33060384698677232178687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2636206802116115355496368294122448895168522737422670561781670300886374731619569994363318595866802404178264181517106863100528921575981073679888236850390997499939259085639845102653568923943506378273097563643996777349608545755403098689148762872706541685568540522039649812511269049871629452043410364137501565892877230445261199152341753143202743227476642189367853387892935441154516932358740879321397098995095073933585510400503771207354331206257975342660535720843925748408037173232150994281506097495467105224106866660236915802428753238847755107607986328739647325653164934149371494389896774724337557944204315727710723415856069287751693411348300432585911812080083876708265174027175857980296641810238035971836989160864641611172624712821866445663498504655026408181341051392306054680883218955232614565472108092029238855581178945847474845344368199899889368202939682629550108053426998731466086370033390719461688056464188372132060049975075731675282024836254285859575239552591818466404630109660285819011810532661688198371192517746997414327388632030323933309194042804194758670272675687878641841165868151709385644821413397778178316640586342360334041525735545797606744420053555822756081232226912420960301199246910905032076405782957307051242127231377440310780646935380741185307051387211703930667918673256959032810069559733353894428688148479446266976075891316228549758541633931036909249158714157212431335451316610130282166097967954486139789192464383897530827883651884193426903109155277014233718787478201411203446940700169484588674667114084298888596495157589325680125760493854710834426288343792863029412610672681707777381481906122893187652529493945989795844729193737927695708354384381668889650235338788315804787973827199194475070416698774220849510746470150460883272563629545667136295211294165871880306205579542202597645976771901983964658466840755554318369846963453906305709897704601203803871143580163633620796568426845350448015009174480060500213178340893372796082961016920213390629122825467189145371549010588698419831938630822919452349513925208847510215368825990916172081925400545226951816935293386136734231690353061908466603516629971591425003247600029940761801707095112616255286492205620823830784230792784206359463591567628446035269760387957633615481038551927015941601776745590734986591243744139363701685117998984624279847936617809214830382603264019758846884817322646808525624380207876071264199863906007313116830100942225272589748292632762253741513333351627604291004035369102242359008296832998812196876048944901431062856635243804328665464926771796405602363487557956100770134868625493947842209726722332949772770713378001361414289815731500703138036352504370788861407634522746707619780947979142942078052522342384227980853621776079746805867862792406024354417933970638810195586620417272314849441525359254010102473974422311510367824955315270179415903652655373882872907186683473397068208954814587746361386766971758107288145793860975118827796884053391393847352116832621994316692547227001186640309745041720226194220607401188289404655894584918447353246436554203274215589364163354406185977861937313684227508610043759672116169856977394042780782824719367028429808788561943344611248347243495115143251835778516624619012876803638)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30507259758095331026126583596062208,3773396000105323967916474635777,6277847115115664653299395338584832699523051064148094227970,6277862078334847772246122606775239188053779576417290688004,6277862084547166471115746995882272180356900957904788919813,6277820169044021992850682609272639816224695074115108083206,6277862084181568032528373191290760354779947456774188439047,6277820180006622480879902455239236713513207881876316231176,1897368297227240900718584612961046646610443756941543350646112338726641901772346889,766338759927525437819700036592246218425526912386733578,766340952179981434174077342119495292850056396285548043,766331816322898932927817441747933410086391687312446988,6277820174524876162076278207640280864615301729539881047565,6277772283674250161570828172379117099625051915921850242574,6277847116212326213521865170260878040760375829005619041807,6277862078700446210822862587400477732899914172697962485264,6277772278558369933823858910928041369062706988517539845649,6277790240413894105918019467653514051444089211727153337874,51428123564033273360346960590299950104853387989185442962871827,51428123608937181843806092961094474735855565110064773403645460,766335836299906133705196471475396470137398194433562135,6277847115115664762194405375917702143570626284679234721305,3763492480381408751883483223579,32174472690159508330012,34535655966782998517277,33945288098829181195806,27451890065298370401824,34535655962384952006177,31584104822205959607842,31584104809011551475235,29517529023204852635172,30108185121534821668389,31584104822205691008550,233350578013686264545809959,36750112020318482077224,360275537912893099765470761,340930363327552033328272938,336094069753274360757032491,319167042423477278177629740,355439244338615427194230317,423142632912737698656753198,423142632894712303955416623,423138205676134613663028784,454574999821002981101966898,374785746963422407639733811,1257898213499540007081870235188,1198400920284492276967687263797,3070244848864345375677988148790,1267801729533547841065361479223,1257819624170995367112986007096,3763491271455336935668464653881,3723878398533908715125376587322,3723878398533872686328894494267,30911660032861337989466484223645244,35049271596843900279592537636476477,67796956609947007405797159546214553150,696981374102595161235098419262847787505215,493256788495342665231177280,493257378863210619048629825,493255017607924786206938690,483583611051007752809289283,4278468278593876283036271449668,488421675800973269150012997,4278468282136083506145896502854,4090253029095270880087980480072,4090296556919147956344774661706,4090301396164705704361229620812,4209126711137056274081923864142,4209143638755366494641562392144,115168220753,4129867110352403048884752455251,4129915477421837873158001595989,113023030870,105504937559,475112864947218479671547481,475123491568991181428037211,484794898125908214825686622,489619974782594029768021600,489630601404366731524511330,109799380579,109799249508,109798790757,109799708262,766333278002964003490463570626713528903776237157488231,766333278002964003490463570626713528759661049081632360,766333278002964003490463570626713528507459469948884585,766333278002964003490463570626714414383520572234929770,766333278002964003490463570626713528651574658024740459,766333278002964003490463570626713528687603455043704428,766333278002964003490463570629133151466465368642819693,766333278002964003490463570626713528363188151221884526,6277802213400281116593877570574038438000702454602625128047,6277862082353977220460926924485218323735488292444720993905,766333278002964003490463570626713528363196947314906738,6277802215593158053350140006045258182992277558137745446515,6277844123421857698325868037605993906049724734952007145076,766333278002964003490463570630342077286079997817525877,6277802213400281116593877570574037228337013077025068160630,30255578934535570724471,34682797512225863112312,93544713889625717408128726800660068885767002658427,93544713889625717002371594793325265944335885932158,93544713889625717408128725589815787887472034584193,51428148119888562336933666785999942966757469436595251306698373,454574852247070182097589895,423138205676125801732085384,1267804147680352996499180033674,19797969280834683930489893802907277,295012731564541987458782862,291385954105665107338073744,766331816322898932927817441747934886240248749794662036,2416750342639167902335458449046,3723878398533530386369204688535,3070237586602510439716138194584,285340734711818994744170137,6277736354847321415385708005383123681640556810748298663579,302264220284781501363099292,421293763937859957367474459095188039802771681874789051712786536093,2416735833167861145145346496160,2416739461273719756116578145954,4576066273292424868,34240472021809630516903,34240327906621554661033,30831778316589461103425851427264172,37192960029468036306609,249913038346299138246847887147439756980,167502525477800362327216208234809530039,421296175056100065825070868359914298114321422586278642293180602041,460619628919076135833966266,2357271183311054189456251098815,26861594155954623846081,3070244848421623515705372251843,696978715322273227600782983254887592302280,27156778182317086840522,268409573888093161519683276,30507259808878185001849201125791439,63810651965122397204138449283530168021,1049896470536797712518548264665,162184639830051325739460439622682810077,222468326869541567297984223,766318296183813875678162573780173111388681912909698784,252563705030938630862968020451947222754,3723878398533314149815147075299,3733781919438559667073521161956,2416739461273719729718365951717,421300393881542293194469516809746259442827282604332732743020844776,2238410805652363463629657446121,2179001772729533281170834888426,34978377824552296486636,6277847115116021595895653348828028376718963534096495941358,411048357058066173695497968,160190797717480926928280161294508758772,2228558066273847025726294824693,2535573240645593299669373327095,85080734133484513781951772922246633228,2535573237251068093547833759504,2535592580064181894622837905169,2179022327420179975438831589139,14006153015856436930172827817199496164164572948,18600106526753745297329185781365058634396538645,2228539928991595186434796558102,85080896402689045958799755536240187160,233350873161523274177779482,85080896402689043596913945956034844450,28484961778804815501092,2387020430027524740010880538405,291384330143556117121472295,2535534551182082505855598106408,84416120135610193865603353880189966121,6277820171967248296742545234851486500495962472675198506794,2535592584786602458074896570155,2228558062140731386156382820140,3842681951956134581177951196973,307092543226093552830650160,2228549599660048146741313804081,696981374102832879579058226062518505871155,4732917986083597563117631738445900062185735828604621821766,2387020430027524740010880669511,299846662153940440689710920,277153449228916991009307096971806906188,82955769677,766334374842908404824434659181543088734009988251785039,4209129124560900398920000542544,2337458098201018016701543389009,3109858921414632362678089488210,2337514919485481402737951381331,421296576692489507762924783374333599524804543645007524735856547669,19148892559436573398894741836928854,22392978635996709780170508754622296,4040787420632753455921579235162,1125473186273193690495435806302118689965776031868655454,9612937585880030404177053209725538007038655396531092526950,309522645611320897482626920,309518217924320449979717481,309518217924197287228905322,766332913118225510311115078973445291390171990520633196,51427657673417325155595806857819627899198141284652121108911981,51427657673417325735453298297333607248170482030384243616913262,28272734691963934466507765224744193615244164146284323238380622827343976310,295011108088942715088803703,2535609513438380746313332135800,85080896432399607344587011642351163258,275661947511497510402856827,51427927431550479901531024568870296144958191389035964447201164,45677323562231731524274072920384882694458347558797,22717170368644487545956448611276686,2535609509748491449034037270415,696982703249649489134464017534816590239632,37045314008291889780626,374188634621758769891206512661565666526988418169378730,6277811195058816379226024415328261087250610115390370879403,295012731672674566862411692,29856974723800044570495395249559469,205712377251512836800827176659690631422393925773019209396620761017,114321883712410851132480703173998286780,2337507670653596706381431478210,295010370201160965587343299,3451274722711960413875151487284141355495802618413671291704636113033156,297428516934256610371114949,309522645467177112707241926,6277799224629878876918319010894192820443027433279465068487,85080734133499023252970383310096472013,421292960738577996614064352264854787916327434195223426543197231054,2387033729982698209565729757135,36455018197933184128977,766333277378483243582405404935426537572911375527057362,51427927407601217946085968112550387181077132104552706670467027,34831632655242214119381,76332696027358731559641257202510552594109107528916596548769750,277154422952952319775224271699652515800,35126023839124121130971,51428270737490032708940855382853321566226569704979787161147356,421300393660701287746054200464713865405572663084660060958725150707,24989077512599129068293971209983988,2535573241531235197771433547765,309518217906306051203831799,29517727199182522193912,19797899952564673418709661704132602,6277823172430511090605460657554893593589198671458541639676,309522645467170511610943485,593522904539722169071787380033591368095743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22366332492134312119316839497414985331640101899919373683004673648671929905873221583405998689425849354024071809460572298114256933839317160538832083807620425488483251119438279569869665555555312022194956924631452607709581373137183271809940130839237605107932028650543871939779390828159047885486393650203713267021676460310229151226407991948686142885236835641972498907532690195527056525599871037061285233365684203345987824868077872221448728037585283752299882485482184635129661290853281601036737556243928777019604710394933434274741461340585526613031800628423819080820551202899418482311378068248670972715989415232168517446035463389178262782089101433910676890944159115685720207597351810852433271706828153653197511710347472235983845184902418103358437675308507444193050459824131148051633349011670074010223819781030412616313139068140738346617711760959722487181235372745050061264376721041285994519045780879173036807121898250059462902195871078170868009479874832863902833894575736042916305162999453004539016632878156437355533126238266103520193778588640966456638471343924137922395036129129052637949221022896113454240199281949845845984822267952747445657306426725975561844079732669389679859904571988338596853395169038374045746381015705586706891409818169338002102551279041310486206415561246156867456308287830081252951166120668177102464259427935365461182077922186264664104730639706827434236196913214485259988917729853378630526014311809950481316324219064327298417494137108145333700294058551839233342535215372660909785795400713711277786767362476640473322971627541430229494686552764182235119203059088689616552674825912986022197654087171075493728399566473229358610454793911131344676083547232237236947487254002330434786220082585114119045513000097289487947443185640499350074360337912662249641447537464335597439652842646889607412465313001753643559757753199150921028294864303086672526231943115145556947448881673545643870464258845811486832030889018280100270377060245136775773384065852579729653759395274407112551086240010316407015009844836440394725177125902148829019106242140091642820332070859495797516948031689560545834912333367563948540505562621910621936797077393591932502328326464052479532038204001777326558100816927722669879779165081805144167463726862412495290621415264833367301369819323864847198135457969793162817146813421515701028318552532815732075054599616780622310071664307530182257827872150931753812935104488220743586534382369263915946733228214701707464100753475272423030308330233667758785453277027198102911245115816062513458812131413792022690886387837016503094238360402904385572382690812139640182939484912645416773115347111669222550139235842817010695864497513501204114996599035498275919084219042830885107541686595720837169213605892348885243409856832099225421615877160285859031934498548056330805146613795761708586584812150427519453407481574034085143671947598919862671225666907792065312338183798669989455589816578383650204879053579526389697094181461293620727449500532252472359622691324219259060708956531626861766348067665974697906584246128043525941714489222062424352111895629887446594570193141117676267906735761715711329286327462495026594487466077421333520615844281148894301661670311946030942384710213656860303820805446085649498798351100425153446967511123588980070266298878163109246066050397884436757110605462985045327295439183639726279865300371427529753528157095406669280071695620614560071993026118948469710911517362137669616039532144862882982393815970879028447204786419809642019280514506843170611016130251175808299686820109514608981376277269981433731990167882468263804659362599772545326899707590337345369702133048298465784413992123439926745791039927430505323715615600991739913838054844239410969230040173280483359513220127017220506462102044174845868752247633736135898530446500759672053566909657404790338474772731655891010441553248310)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696981374102832883206426034821534257518596,696981374102832883207163850541287111137286,25151356650877569018342764038395911,13955308070362652726132898336479240,309522645683378491520423945,3109856503562993133419739551754,10225193418219527299371861103900852836386578946086748231710,193451598171349688572155935,3783299521305176813237878626336,3451292826677520933017242353178750173692436310105233266800912250574884,696978715159984189434856885181354175928359,6277811196886094801186948896561374316366135619543377516585,1862070986719092325309359888433,14929656121781454110424799922886708,3451261559077653250955206699441650532273005577760014512459574513375287,766329623847419151034521699759080911134365848574498873,67797605706495997293460516603259197499,85080734143412216745436372754323118140,37192905966481298561089,5665069925587676673362733793092482113867028567,421300393881497390018164162148487369430026909590890174525549713496,33101942368427631102561061720889433,696981374102783355926363648201103472466017,85080734113695610434880810926968805475,85080734133492979066594167933251491945,2535573237251032055952574290026,30587141469531504705757496295856237,2228553227175538874366101297263,285340734711810198651148400,51427927389636439373950604810541615257548667689183854342838385,3060342538067312797528396535922,85080734113695610434880810926969329780,2297859734160186512993977931893,3451274722712132062360309782328003180019995962165586453821165984422006,276876482852898333780482167,461828554846816746537982073,272040926535779680723343483,123626479682905264308842688850356738174,51428270749456076249550363099114834050051668216018965833390208,3050424501049752422387882268801,290175846667452898950387844,6277823172795708175649018825738846294042593796481822890118,2535573237250959980765545142408,2535592586705712329300706105481,2535573237251068067156602034385,2693894148418124077380078541027,2535534550296422617535426107666,502931885031655350696647055,9367738265731277411833979673708073549715410738048250157457,256319134955980041069697439,2535534549115776944826393336224,2287990063768852693607158782370,51427853737054257244604798381771078110016577268460944478312922,35421784130496021436892,34481304692310739782954165007096286,51428123573018220051248019005686653535184916923275202253953505,301058541308287839143500259,6277862078700446227156416199605523979141895329422836636132,34093618750726335109609,51427927434541808556203906054149321600161411215857501716486635,84415389364675969903850071763343514093,10304702164990592849198520632842739,2535573237251068093545686473204,2535573237251032038360120007157,51428123608940468795204281832215023038518437263398368227760632,461828407020607583086942713,6277772283674250145237274560174070853383070759196976093690,4050661917871631396599383661052,3050424501049698372587767831037,33182547059809696342317043955210751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 73435887494035135862959110888008970278359685153853920773776236820212767270651079843905433013662142168543130783373425355131653299650838159788466451497014366650086164213534793152337252389281503542976452153929858104896921714883772589324953333695548406446568833707499971880717128990539696031407792068708596613836625779917195931716650276035445999527597532428260332173424342680749149512253936664485482624367084190733981553288326005578897278377785227671583343206430472583890473765719115596223081813696588227537431931940268487540290294393108447119742256874093083220867810858271304763126059617333095030716069645473029524513360518600696193264594166758097261489859493720793193078786832775092575733035194654309039142500872095926077958150122151717305253472653244040330513859284061741199030405201083148904286472118917599215498543365801536995776076233609791381278724650873619793996698245613749375090898925770505590624751992307382826753684109858782176873097416945699189931547799927910308050894942663181337709684167066136677639259574738313963486404523442383284088742030727436045210348099261902579867039634724393351915377205972068195867556417184168554155456232353904506281794462655711323942172974509536404123768801752412867987773970629489492506578432077212965153544521202092800537305092854927983916189777916400085875552734108198131818615995120437622155823693575715864838272592731343620949288584274292918945015587652376104666099847510306927692618604070661864763335314569794665178017296285917085379689622872769245216203539995158584469300190396374636945644585095518947669373294240445976417779593769673330690421292778618400795266051056121316090992449867925635817661087547674201754010517929197694144924866092993614423263231350355545726217229655533943583232415375883089597759889345004453910015670317773935079526982844949309847967679187465796205543337958766574117634328937976148080267512639098583361146733675290906726274795150625234544551915653850711058930805270979439623772925288379147102157206583119524911054545388947776198202634015694409804523242442222286472450949372887864888799701303851512049570037350192724413948448400838411695279873108961242873067118485787491886497548401990323613239608728141241937319404276084812445809649879502981655599281027052112541836480794367919181698369039235821413563829630276946287685096195369565467288627648742918953729548192371665980544190891282237184878658339993231780511133896960393855343711484140200088433897797458008721886125948715324415970930767850192283833743589839422751301582642891272643994381531604349689497207943166100841411768812729143721917003178481252174052080149461744531565013796393287851037901254393095154000486122407595380385701476544466418940143219749670356683635290791531163508047499741070564535187306988140693922698360198706333015503179836434709420454030355842421428320056463922253519108256778053980969328195076327670217004114098449908655523350105433219110145829409774089771714466362954784763697172582246168758968815913725315098494600141118013816272031276266181847737061048009210146333662478619188210845113639219662411793785748124666792294759102693484)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [18243686561005654557808087485114705637470837250,231612340970109014820896141188814744171526939553178947444386733813496307653123,309521760167550372834744837,1238086335987229873867779774983,3763488853161210035830299433481,3119751561396466806824578521611,555407955725550533873889756378362844355085,3070244848864273304883368335886,2535592580064145890017490770447,6277790243337075786541413549046016002622836437931066268176,421297380529373433925429958328537151576628187399206329786926766612,6277847119135507894145259251653379991939123055209531972118,94767127063,421295371660649700758915304879655388531057751173601523389867366936,2535602251470738844645611313691,309520579431849648767408668,51428270734498338232903631550432980274302722805110457987635746,34241282748907394603556,6277865081720087952046532749831723769810146729110876920357,6277847120962206420507771746354968887626726703447967930922,6277802215958667207259707718617299109675467783291710413356,152367255363134031826592872712167949470406375840305,696978714916545803743622939935099366971955,10142413177601617588666006243121719,766338759882994726154958345509575163798575997162756668,309521760167585557207358013,6277847121327403423878909393308794911058790397546224556608,28484673513235432610369,4288337944261762636880856685122,309513494747086293048269379,24989127097901136677734560738089540,85080896402679367025142574303210150500,309522645683402684265077437,454574557099165003281636111,4090296552196204942345491913488,3050435381382074904257051630354,3050435381382074908655903447827,308309291618259886177229591,10385851615279612319558610195356440,3050464403865959064571037162265,309522645521213711166446366,93544713889625717164739810347618912163403383839596,3070233959825051595825124318061,6277679482337803253217301488548885563332237350077948369775,44214974365898902536844484252674918008472383724401,2535609513438380704522493205362,74445287386268799915788224592718535539,2387032521352044518912463149940,2416735833167915194939288623989,44214974365894249751705042562472903095274088569720,2535609513438380717724418382713,3451278015328479027087712024652972450899154877184532570853022151089020,3050387024349290319090063022973,301058097577522590191426430,3070244839271966386558696987519,1938474340153056681988588876679491552418689,10304612959555172107361790160673666,2535592584787088910602568506245,421296174957990419656121422752484851201865624021200042525726219143,6277847120962875442863727665049214959174906154293147343754,6277847120229849910075071759246043075782094672173251042191,766338759793682850350798520073988243132762019998342032,2466271568626570575564973415313,302264220284781517201021842,302263925118848729359555475,6277859090295240887387545495990777775471891351823468338069,51428123614927877055225464022811378865159609207634440897305496,766338759303180795511032878845061902703437506298649498,6277847108904015085700675568741473731859576450272309156766,766338759927705106909434292100954880218250886002383775,2248773312146818621128288048869790425095081,51428123584990841464262774381328509082889376239233288333826989,766338759124660494394879825827916694953311174818929583,2139382855178772791505962834865,285334240503053958726720435,35049241881443712377145271124761524,30992779768966032055331598674664373,3783451845220452324605416938424,3351078359224916922,3070237586602492420919582202811,766329257758353300195965215187210767204090057596476352,3070166259093691409269766527937,374785747035484401603124162,36158464879360094444484,36601619197035313535945,51427363338481180160170122381413155640562730199560222437415883,696981373615926269470767868599715203161038,3050435380791761079494198991823,51428123608937181308588208196359519338998326566504097260116946,309521760131528181208062931,550804898609266247932789832295062168526313796029455321,85080896432399606901774991719746804701,3723878398533872664338930375647,67797524626382444011397843746247810017,51428246199602811619989924948469889364410209218239448556641251,459410703171492704633396197,51428246187627267203700506436708895845132986155178737299495911,3070196483124643542324197759977,24989077542822274594695097619356651,3451269787403786234566638954259306769463138171097301473859733655264240,27585225986602111447124855753579506,51428246178643780899361404713427895970786427821996197304212467,307094018911426702230723572,421298183900318839036608791594078532233820805236354513472941595637,3723878398533602450560311925750,3451282953047452612598547802197852423471778024360785032983407733644279,30505982130228099259251362005556216,421296175129671830619428506974158282369346414234677975095098874874,2268149173217337386396398394363,243021246520722781740604413,10304702158946406833337084407159806,3763488852275532122114085493759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9046138309283296056123792237647895927625563358029391166937557591244382655697074271430713186553181563461270190015995318210855749734290917098876127129829135691786421305516120548488009779865474892143771724474009079274671571920947826972906824954857776002328022862085390810413368323672007822357438618204240237498697187641036512556494392684272350084257215698784605496800542877855785006564068865189612561730730581158877539370433464331701780141748665101078847740422061611223111035698931518327748694821471916388593574893503487364657165028651358873495903147232745853663258600200809803031167317703540790137532577343296174008268081239266539655628867569102820448458897235854617764955379869403735449879452964157262219894871818955344738878634485136090554511094900170702573073330280272733148540846716331845189159487804796174555486897132536195426826963520711267776410853221883234658184041534545421758481452856935748649737337169026349592591733109043468373909630628915561970887286956958959417912162972145447436318788735962821184497587760460276379881876161126263685393305089958210442168357846764160280312276012562231074401411264171967090031723387165626840370187752095424506141891477729566470559685133423469916604429177617370045334370504171724955648805556666099180650429558293984267879316877808572289697924407263452944110451815931256285342426590287554526497102102436575431904870117623140157579528486326677247479740054825236542804112669079867301568016445518293936506861779053439528931768368421296592021766761827837326273997770695305077843449434721610217983080417685780016106851152179838175536212007461252386632483660343387612064909711704911750800630818354452168064167689293691344085979351365686741702284223964631297605681259432906645758834305503658727718659058820074841102990037219032929350516483834093444039741691752046577739325625928110875333046675023436704780091976058141010885384779657829004827790718535593581647877180224528899379473582332156656650262836537154791102116999872368319043630121849030023047383297847318921992370151799087126696704632119632333805463101986372563741331868448053606878717032762234316052496025135767214438667380160311809504221305071589183993773399229582930338398128281360656229166684811920061419705895531278030592076725237622968018611738221496702206394330572295659244671929831625283132422532145748246541953655889289862612490357702609730801235822099645612876189600648320456615116234191820300023041175784513699118029692479915632673602500613128366267724783670473054038543706067070722908925699115027058385607840586399183398656324932063606082455550488723458379564470863052832760848562307302731466007326815240371129256931884224356207893110730129115054530333162840763500603897108438037922344012434757777649675900257049497409928503746524747348058083713560894685039211743471570582878848431567091129682399423124700725974310132799202405089250119889041070882524892939617273491459066331296456421369734197025314091984958112980453895297588365887626960070503400847912929264335522154385050390493605344059420584947178545441317275270975324441987771323660131802854728277881575918278991839284769206977262272079420771570866864510647522173284274852098467456988545543217453308708596587823425912526884025594458814564375258601478763039271944083985306686224189778167644971747461)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533818590357076352001,5575845161403293275908102450942037030537993241,164843744690320266059590640981327092770,85080734083975374691255843334925360163,3882326258719940343936451812394,37192960029470452227116,3060255481682175350000681491501,766332913162843334261788530302762970222870213067938864,29518339688731844582449,6277865078067716700928880322050402994404986341250024479795,37635411574486292732980,766340220983305772386174987303561297231807673068297269,309522645467177113512549430,6277679482337803253217301488459747835874591897139337894967,442483380261466868974722104,2535607094257621028876032187451,276876482798848542256012348,454574999820961199659195453,309513495017311066246388798,2535609513289851920638067121215,459410703171527889005485122,291384329711228145885453382,372367600176287969400626247,6277847119134615749997790281047870804745822307386182212684,454574999820965605759786061,2337507670653596717376547757134,4209143639198070324804252408911,6277865077701449065780917398530235165693522185190827760720,51428270701567052545181687426664933634985737667657908465572948,3783298311641415384663353433174,51427755753133768386160706417743930953289209596329813989530711,3723874771756359772857562864729,3050424504739029172934121659482,4090256657200985369275139726428,4090256657200985375872209493087,8600633083084024112648552952437856,10304335654941447557899518831369313,10385831803403871311271209145769058,10304702164991035805239073043881059,7789386226204146541703005213367396,10304702164991478743359784409111653,33832327020622881016240913838644326,33832128924828120053757393903426663,10304672454430092956103678298135656,10385831800987052239343518724267113,10385831800987052239343518724791402,15091123008167146522075523541245035,10385792185695245956060604315507821,10304702164991035931339861804751982,25070296340730316931745904729922671,83086648750910034172654521025814076528,85080409565427757499354152972433267825,236630168396478300087043061359214992498,80427462463830570631743914838069910643,59819560017913150879960194246011722870,15612209523925131172426983630989572082039037047,1137445807864647083870656279453923267145172274601892984,1248192555934793988723529972610682611881254232887860345,2476152119350389041610709867642,696981374102595161235098419262841076456576,28272842538332621004040781178875250204951625655450125834332638308321336452,2436534410725430145565474987141,2337514925536680037839022496904,374789290035334453138758793,279289906552890390252821642,3109858921414614328486222699659,461847149182795861154798734,146890079366030557442249367263327886479,193451598099274489729490064,3070244840157428127491186433169,307100807313395377035975826,454590495212163070087044244,193451598171332083767286933,2228552021201900888468440915095,1862074615858022673997233527961,2179039255333403841418693581979,19797890041790804217986280237178014,14929596692195906993150097472232608,6277679482337803253217301650827980313506543357716917001377,210375526448060995361053859,4169562199379942833079845461156,6277757306934794191211273169361670223543360348209515207846,299839283726515937513872552,421296577084850274418890403766204271217140945275213373104444546218,51427755732171083554626933089811251142499511925572520589532332,275663571978020650780597421,2337464144601003531920529038510,372367009952535204732902576,374785747035486605189782706,10385851610443466391306522017340598,461828554846755158048349368,10385851611655196043942966307626169,2535602251470702789458702376122,1842265156787323341012868406459,3783298310312817347042902777021,6277679482337803275000025918531119670128695192668230524095,93547211720097247075427232092135120381002988788930,36602663981590121454788,3451268139488306865611560222678444510297802117827347255717197092625607,13828062750559752122444583633703137888890035404,229721881895328943919570125,308308849382854663074553038,309522645611292308568743119,10385792183276066169276841876659410,379621450331966117467987155,2387025266911683102404143881428,18199259295180862886298241711057086235334221015,85080409585238430070431362307766983900,2337458098201018027696659274974,421299188408250972740710792720436563930882433460522350876229508319,2387033729982698209564119112928,6277679482337803264110989933672173595923348496456642600161,2047307549526969251736977843374402010094818,2387033729982662174168150744292,249913038346299138246847882733287087333,6277802213399790462085225615581321519907675516097397136614,3451282950234256549492171703985880732939758189959970500511945960332519,290175846847588086878772456,24502408684908899884795727566806249,116070898748993955215154411,309522645665377289028508908,309521760077484977357626605,3451261551242800319471793375490441027313079071028272488574329518693616,309521760077484977357626609,4090336456340667232028647300338,2535609513438380717723344641267,2535592584787088904016773520628,2535573237250959974167401635062,478753220615010640693239033,170161386998670448077975268174285118714,6277847120230741977995967469700634429283034572128131620094,473913974660849086315437311,1822452069906255648387078724865,494463942418609938515959050,2297839181240535336186712071442,766338759615467451540651893042377754270394721295015395,9318339227223684317811447277042209505239482386374743956965,51428123561032444632788315053062650451665158422718639573343723,1677063050944647349073331354448707961101805,4327672602789210145512511949946107016143658418321243946307020622245238893875942233185718854762317899916087927091875159551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 84753115656274516287280268474169257781702622749843255982153141216204684456596804382655626004058309311105595471838231004022007806522056329263865150589533873276816085860917164560233492978375149066307350169867465848620193408680831547802150318735544334553934131680942113973506670571516393124937650444024635072456122395869732508332337989509475076162068880376956667877581963485336793528150608095220146694062658161430780787738851926107511294867669926104032214691011293940883052649215314136154312877518357925849215310127639181500167305799518329059396923146233169309451690205370051504313775240322871042124564231796914141219810722604632992537453928125672152483231939757683345884592035498380563526889970478632326039870268370612870823890599385365471237659726443321287374024683841763752541139885487509999281115201128540959708353461544473928663979669906018740468577314453799284692805613386115974971638666080321719276165505019625345543410491533895342514597819706710549166300190384833869389894420952523511617113752674143721523545301489085491104712276762101284960934705006772818254236468922504442923287657916211960601962570039457221689861404545755513852830127426552808533833823742237885168325078492104523365775661439420894499829977336233771516835834399564063271233429366482611566230145403079614230229558868805158536622089327999850109764921125248086931835965155515742620899363652387822565106681788099594603270331398272526289468539891617096224455926608203433438135112850611150862615628729261434565859529723888322069747617426589318192676064914806621189901573524548834080184695469074928573835135080217645158722446581140205665658152420678712322327500190732485986786781412199621710572602732121637075725836527570347423772310539871170428533509115876424509681913528171447998042147639617653036642481757717482991068149357579591570708429534276623285886105834610083501535331178225718708048089268786383602350689295264512890857461738119249192548153898530315285227922396980005421185016318911025737796680756109360036016954990104880275505704128015471419670041932542947027255404520831979290779991186088879860669378858565977251808880550905860112463707020888459819127629326701062610255750374339688172352376760154680205375186783644371480878137986309689813414346179863383350756517391755020025613467613773578502519978484467615118777834020073675087767424824124326970225807051258810290125773651940925859123534912583156278422852411115096920918441656572568449974527945264996658031610185292182440332316683357238458531714093110232539639530334152223013789013349015991154986984856587465809709430110517394297420972841179183949515596725457757944501363418860755225182816442779881078113204385568604766560064570360654599304861904814221053707638171542058211014943233424656275797858726047384310294975988870214031599756268779416180906663614209087185230328875023480954329965976958741913164719765483497823002143397182026194839449732925293612935469610294393018589986208739881718397919656616238522302904018794678808955840967490448327425470141979557771334645722655134090317613012266667825697923633427586609350604821523392373590453098508168924949338694160738422172674998010569640905853524843827123703229257990690436602477432508907694185295835901938446602119573015334382282037258845315635324643360640955953487436153449758672445629540937696136228852810386760501318404451776291859769108541001532406129516156600957599510727305063714864113817111674209767422017164382721842)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93547211801765015136452463323344863980065192812115,3050424501049698372592063323733,25151445730569651220407800007073366,3080149578991026780494838079063,83492839010,231612340970130409393444430903913724899195517003609695194278302998277958016617,85080734143383198392956350007671037546,10385792160302638583755159471169133,1911609144309427916661892882032,421296576079443398373021635945334853946350546193558020252746784369,2535602251470486610076297371294,2535534551182082512453205139103,93546810197788663486917443594115738556751638011723,309521760077504764539871053,309513494981306463580823467,766318296273038641190232573210854975223859108039204830,309522645521213707139391455,93546141175432707568223197522567559105906458599415,3451282942801996443315661540620578352999907361502553682904510204583935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1983932185150455923201024838895152042314845616863650876178994475793875840753971149164828083422015927078148969880928544722357809719347253174682546981741514485588319855900231063120689786273061833577870784544712781769008591261608363173401858731299156014577011167951499425370008703541866886967887189158992861135352663995992536112974874123710844986579722532853303791506161806211800931239831210953952684765448369600098477276278069560192200038909073244924128130710537362429758956830180520958188447428209307467657247184957956570253733640332301931080018846100278834699547806972096115834007105391131591239068840613222992090348531236979520393250330280735975342507077098087919971119765428881540168478537422634448027604368442798611343259186065118896673658104264114589524263016391380382271268218316358341032944484736583999550095317975985657512333953526036733382999197495942320422757153685615009882989618639248737986746750412462381520722826599977943643859354526708925019599746216651295320882860723618159519800439749972475929641111042571089344181012787724463463737325879383787324363901454736874782984833237152314163497076596767604564151586985456669516152886477130539341736364770148038120753079222427939503128347468787716032161715780854467665095995408482174629835749562361040766561555575481924025636552042726321623063023965508054392468441976733640554661915784361005279834695887035964911149205910401070772078626092647309294323481031226461052059323148201871187905010903926535828383807366599993738736953360984766063614581639704882950516696015628844487587123668524904967625800094499332260169473087101727129596671267440406807431426165365067254681440487394482198859062837722735509518537970560753068287214766923921398699459058552410763664202441740767707246043355832434541989640975657375258272890427727229836552207995450213114998583541323663470370313561176624661270009945861358334174646570784525097191210420683171190666927848022973548157569998269552829341414341750310215619774773845484506767504105860965145968691534930843737106983713481819561210658233146343785851054524808726812449669574569941913736385924996652711976146749440935270015529319075072905040956007893538746452200316798745877731206793497240661517478447619249381532565580904378297637002120159126164484787147917821524502262821887314378774653674355836839596709161051420128799554825456110237655117627964559456920561757683490143929470446951003003297361300103603204497263971216788155598458599407656771203303277609016392941755761061299489885618046440324084650239947373625308383034629389489046876522225338928901226502944180044763234400122818184590706126860555484481079097710567087189292911725909126753476308087081563453749950120613017481316211520934399346641327354545351829686142520801188348014890631093846348069834949828004090263407154911000142105601339903030397210838983638425215434219171765762341598648008375660019801653924)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3763488853161210035821708484631,4278471909355921905637561999385,302264220266753909519622170,51428270746471325957959019320373309103918519047416024812363806,2535573237251068067155528163360,2535534551181866324276317560865,10385792160301605530045040577781794,2535602259293131190792571592740,20771574454571847300544948117348389,1257898213499792219662293147687,139590177919436654624849254991234444822585609560105,76740610311775209225770364081886170601430213737395414565134378,696982703574227486886433140666165929943083,2228539928253725423486414692397,421299188653489170299335924411434179277060564888775207240154357808,291384329783294536016404532,3367314186239072009213235208245,2179001772729515266772325408822,3070244840157428127488770416695,1279385919604678477484226464145446499292838028849062791044756636967026845758150896969719717949,17850679645947489401656219202363456,3050406367162458202950262366275,3723878398533872686337485447237,421287938615798040578694266332893917044598670173594712045718216776,10304583310648117730904779124875341,139579116047406914187329197901857014482057622167630,3109815400085126236027799543887,285341177433676756256202832,374793864827864733374980178,45749042318667342389332,85080896402679366139698865363563618389,2466271568626570575566047322198,19148912316906225125729595191337049,80427462354844692869505417152080158811,22828256795855682375751640342322809937423737005196349893365599866524772290975452242013,3451269787002051735478532240112554750497687819329271515261020652576862,1109328481019049873395005071458,3451268139488306865611560222678447169483990158459048640982132423270499,2535609505025620477231066161252,51427755738157394261134311443098151905064956809333196421734503,3451190793140617548420663429777310831804768435439282782395164071698536,9637098279260892955230969453379029975648462928831578251369,9833257708491726729100837872854269551151661536471079329899,9931337423107143616035772082591889338903260840290829869164,10004897209068706281236972739895168259574594473717401002093,9833257708491726729100837872854333631009295692032837558382,9931337423107143616035772082591953418760894995852588097647,9637098279260892955230969453379094055506097084393336479856,10029417137722560502970706292329509126654860144110580408433,9735177993876309842165903663116649763400062232651328790642,46051902816579782207313111776676020819369604298770741566546777391268831347,10004897209068706281236972739895176724859453052505636085878,3451190793140617548420663519105538800878041176607233632426363124392055,28272154977407938956662074816735812006565508969897154975458438397676986488,3451190793140617548420663429799091561743739681013941697053714569896057,10029417137722560502970706292329567156422547405387811987578,5513815960262711088781672566132632070740691970087283265344048499728508,1897312203365792447962937072891018849143807239212404232755885233819798108754813053,3451190793140617548420663429799099538085369116915470672140254631370880,3451190793140617548420663429777310167596478179147184355654204989251713,421287938615798040578694266342867995177568813717706127684803960963,2387033736918908172859996250245,302264220284781502168408199,2727366891210845960451876814650504175761669497703096234379892579985052337004748937,28558900526089675608294316799991947,3783414369257986184012598550668,28272154977407938956662074816735730334143121470853417420548867583115468943,2337458097758224101338476224656,2476177510334664025948669976721,2337514919485463383940321648786,309513494711057495492436116,30505942512520507732433790361706645,3451190793140617548420663429880767306065254806208364907831382365118626,152372072667166681475354252415759170083832819523751,2169124849521097465171565715624,2436557382677474330519436304553,2228553225847157128277437030571,2515719046891646965199987908780,28272734627781020217112931332062310719699822958338229800558843852219621549,3723877189608089100496201883822,2047298245254923034478868029059151326519473,2535534550886862549679277121714,2179001770811053883106263670963,1043088754314148237476203923628975233261208003162683280390737723979570294397210511854630478011,4090336455012501658721559584959,642511599809138600658772494793726065516736,1236242590072362033366382571112953186400325769807601864,411052931922660649335398601,162184964348551785822043744917118853322,421287938615798040578694266328906233037432045337595032411733893324,4040782583748739252703300100302,3549170796561998031,2535609509748563508813944889553,2535592584787124941610959249618,3070215825937757376390993780948,513810151120622790387409109,29856974723800339790458168908751062,274490611761449387114373338842778411226,31879288760580645822684,2519867467297575338252837609505952689959531921123164521178911090581136528873038047,13827638161251022980858019092080544924147720416,299847252377682208361980129,222465965398034567656087778,85080734143412214383964900943617302758,2535609505025350245860261011689,6277802214130541280750677074663344806379180896024796733674,309522645611279106643566827,459424427603199307835678956,3451235223169883180175118762168159217354496193023133098336368480100596,18243719232099670529236393249333043875270959349,2535609505025350245860261142802,1911609143719132115099280384275,421296576962235661353411280883143388272129500624007700295917642004,276870284008211258962714903,3451190793140617548420663429880774618442022476456065561872324226130200,6277790243337075895436423586378885446670411658462206763290,421299188506312725865443622778608887849767570675403566709520867615,421299188653432297788568953181010202446293731988339336254858862884,631603954388920033909855359428586725712165,28558900509164714169720502517014823,19064335817168332300845182897778673284893322259779758097854146854044776934470888595754,45612240267955462513535867219279049349910008501961790748894541827839041846,10142324030199653918863712181592382,2297839180797813474023931683135,2535602251470738818253036757313,10385831793732464285971018409091394,2535609513290428392381191332165,2535609505025404297851882611014,229721734285345357396648264,3451190793140617548420663429679287575110823636755260845773221173272906,2535602251470738844645074444620,2337464144601003520923533877581,2773151323824055709160515969358,3451190793140617548420663429880774617792717936609598389155680219242854,2337507670653596706383847399783,3763488853161210035821440049512,3451281304328724855962469684599441083018018403856318813132920068022636,3763492480381408787072150282606,51428123573018586853943157391861614444603835477490747261198703,23071090407383898509616573080675749801484431850486588690488222097623119517937400160628,85080734133499023252970383310096310649,20771653691198022821730477071802747,20643139705166910930289308124232096539276449983323125806801144662120684287424261726593,13827463931362977752884127466519889262379868546,1897367391054864991580039383426079379745136427797975517012645697992586556477940120,28272154977407938956662075913977207951707318262062363661104923253674287574,421300193038654022839890047375221207215743091500035592260014055899,231610684362195393081196881930887896086651517008686630189344244452569602466290,1419778841237175533917179887827740227089707150392393783099287304034007593453572121456929709882907971316257175487730759219311951421951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 154799848229549970814668955540729019432080152211521681774954025875070049009171338010837629863659515632972077616158411030575450160542096934605715901906580162112229682365516962911744740892231282169087847365893306940914261674881167872163952708000936506068155700621729980613756389787469273797243019816516601598997718281289468510725254723104276432644240505997219272122554376088924183774114174144322083665702839497919782747011660409939546227861085863952651388336074034506110035303009104056314498214124635435805770165102062758421038044890931939292276494911204086420417058204924179341589683068517302224805163025371423361304717422599389458921139674169475864055109632335280059129163888550624785643590671912119063774072561417110071361614657166373413118859364733854407350289803644548987268942413572746608827261543049973011260239001441110403993281144167833183780921266586574186082947355506677089674978022038121854451719963313836206046589222224414347529879412582389256725248067553738226027109064276410345414403523948059786992047806480550288914040433038349908882711651766630368554675553173505729765566562517833392575043969630277254181010219814866575194883748533197105815767760488193815764020035222060888541248424834863249711083899153385201943996597323027122545878725765002374302466905563708709719844578777622247782450425220843382657513161744338850839894671086518934837776856269674138558514844414507675508983909982851579146326593552497774619647972571661879163944366212644522530245212406784438770571069330586480788771796912632130749770916122340181037872702131315484571875393489504884725563125316883585229864630656561969700328419312753425397350991690626820779756359933465225926096888135010091830083422836724616457030779907241217927980944020686196519237730463435849363525753074914547660213865185330812535988105832569725114677819509016269612560908495082500913453849753867282348784959547618271020621600664177748231869946250639727959061907159404899747011264248245337853722528048603209463389852499777597728946586848550224334324659578324647995469106688611578018490522949166154949397079048463303265776865997821116786660438488174078062923740786153478786120073202633636845696458649381434804726275325624249055764051516350408968668328963527165995035524834040500039706775577407883641757977016705227489529283984121633548992578413885088518146029940743867457133833940636043152755163977386865835312981505628289118635917393519852804817626800768914657893004117960078870130130051363642644401376155070284066039515016406157507627099976511359579526993653940143228657229660067629401669278996101255402527243810869535153970701046802953002926095002640996233262392917907230022563069570007501637926153965114638427577612783741290669793800391980532519525878441803186275990448311420132585355521399962263705353993447014372311795966233934072397754571801193548849076208271291209000307008592320091850139695908884004862048553337165943541051711373390712539714477532875052408264735030546510214270285375026721595054182036338349584783273720363961618642402109442125595809942857233838144283847852603666999430206368709662070267402220759989670003404091865689017927360424039179799202438128453532941847260051813941530397863112217173374674532112765406026770357704954445753769264443910594678236559659117292340818016948616254761999168712898469631207000595838051257100359688304159164125536419457665628468919757706171594298747393184082502151133999071907691899735390677381719385738448415545946165231215298791460031754951234284061688087568)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2079934112619932664508394110658281942753829,1197922217317510908366776504816265739444776,34678552803349984214332353719583419774348993851716333333360149155384926823,49819812197221849326951914746087206875783923252540755185771128,231605493574925835932975725887301287540386351202814883111771531296305158759144,1897312203586702272348343664693127263014444467847368609826252692611916687092359929,2248670961509874850176664857702510758208258,5709682307679341326540522897577921457736131333,696981374102704072153261735633763421201158,285334978318753916881773319,2535534550296422617535963112201,15543100236135195504897902030042839716136245117877506276655452518761442099946931495697,233349839945800144047219475,3451190793140617560397670864454210147220553836489312871928494405493564,2535602251470702782861632611134,9220421119245622115292469123201756593450967826067097199431,28272154977407938956662075913977207928444286842984688194411346909433373567,127330170204363795427994657750863789197404958733513386535653096358358814815006252439315328,1897361963742393758577974912360219235955406703712283870473833763410489428225041319,766335471058186932642742631147132391959185060699448248,28272154977407938956662075913977207957027069970717051282990108969986630589,3451190793140617548420663429711954682335233731666186851212679033529279,2519914514790882681920081558133800847079644773354630297451382636411608234664862656,168832077873166113074428949717641896898,6277847117308452327180514450845765268907394540642745328581,19960307762851802840660115499066311,3451291179565755806422977756851668722530973094874415665976467141305289,6277679482337803253219295736210562051836621320936534451146,2337507670653596726175056700363,5621570168039524195228651339926272072676953649752287788885103050171340,28272154977407938956662074817583262102845769428760006878633808937904907216,51428270734498704054327870905555583377877954127567472215598038,2282725268539551770025364232208161682177524305768284441065694414349125585564017624,1897312203365792447962937072864083009306143892451787928169225819778691384578614236,278652986882269503176924344751972326294373568609450278851930309930034890220511,90623093402726339833058907257743038218361736307684,224885735786915266647892966,2282725268539551770025364232208158393486635315663757460077341377898383664954418152,209169109764028547329696746,421296576079443398373021652281547976966928597537630903602930656235,291385805829104797376521200,2786699488393659196175989107593818883747344038061225219404833836586128451943212017,2773180338043726460260708918258,373644538614986356747516954564753230210973031721342585275873109792456978375679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27344925958913585835709400747105118033071853735791880739439079616302397868429131062095421845842518255701501193351806456914418619951359688932280113431876725104927785070690352928476430303409929195184269321957526491360850164134847441619777555408731203166993780645518113175323983369183954873083968597637586441560905659069182272518834494129127609293890309548715624144598186775252297132769866209423732764512855306512063878208894404505261132176710092477810363283562599539725122545802361959070043421776388278095203253737114970209543268745441377880605984400117456867387553493022657570213939822179576051248247807442851742015018658051999356155803351558611557715041235495607436832480635251261729693764518310122485136780628537431563340860478646510703391337235973526068983516802350060001648211433508837186861637812247379370653249510975971634077024027394805651143667775117634602474189346718262307776003011167914320391037363625528296969673034606294508195860987330884815144808804553386982633318937757171116904993969634938377718718039528339200501635521680110313135011086575909513722349703201430393882505775486087654339790942664496175507390497326640542144005204221436060178624574548302244725330583593237870606185795035337250783808612079906232585781862596846264429045365211671343564404710148810718098757383564205364748841809891948669134015242912749809413668297489208621106620875557062721370172196363084938303210299090868153922267003528578689650288180804232184503967112785393528358635617550830064158550631256432604867336947132184672611544600492336896052039248614154153562117339048424743160591463991595500305576424700324636969380135095606033391857577598749009625791395281117335704621138469219125436950207378093180206917793512801863235671479551292891126177531681048099812011236982676040041990639961154835620399025174427792821775222530038667595959413054870867729836241343730050317197883153081006023692663158965662574641761692328142116303947784637702596546838636120622521654476054960442726949956739554802949470134390048409987368021783097511992392659583023058957398033844309359288748990329449699750014318482753662916696271097597271155225852989171970438153044001098660937249223373051445640512042728675558102640690044346631774100133844559369703770577808287704166031431437622993675765636507991772989434929246637497314928819298001796568144445768953892912395781049097232326537260226746016056480418075021179326973981038922494346200259306510225362625428073249314541862403022298626137893175473159848728683919346766985604424639456226996314245916215254432287153056002271485217635379923871350644763111005812067105863133359865077322382698363139762980917197762766357575110509592145445460426790054782679758107776000736047948394387453652770425300566795320524683703183708564369106480771244299693327966941663353754079918324342464685725074614725935821476321843106080457967973612234422205181441998087360195310205678226406087519425166046015016404891010804364953380805742108911382112171371446864474809)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123614923492773429818309237944058361691486153542978642954,30830500685095894815801069962929164,2535609512109260266931011625997,13738435180456900488294293332723388990535312398,2535592584787088897419703755791,113643171509142219110277839052730349401980532433951,2387020434898185766802401928245,18422593422227070910214305196627728539778098230,93546140995724400983187529319353700881857415816256,11419293827321685770051486278166281605607892074,20771574454571847300544948117415024,231610242502198858358797116405152439232100317393404723179656420997305587868862,421296576079443398373021641392512154268224150288296921312500524231,1260185640645902907242815131148271986925610843676157129,16530282385046878004539,6277808190575799503928602576818880424155610488410201269645,6277808190575799503928602576818880424303256634933357454736,1393956762541538329431987390946533797864881,6277808190575799503928602576818880424155610569774061725109,127329077134421331048427759359324122655966655307028574226577715615331986609127866357294591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5029356245906735100813967967374341810615113921734657593233667163046248290707751785802290369840363778776741468742048148305731307394834317781404495282184601946236441454251693979183048152989555679042780884954248302154558910657881531414052424724463421693047691909712435606545204453644986445497056173952365013929165610858095495013803182708825532989658108040113462119353889268524242670474522725816878492162385145162094332029566624114734746861459019331786701419319912432186559647786378807617394943828585358083917415120193645106439738680675737454796822455312268699752559334151540512621487295083032394934575160511505522538593267102942959113644835564279361747201968936249618995695063693661117708961321166073727607301226153520712186928077573904196385684465725314972299129452850264950284880789266726651316808083310180144119879247644350548600119615620827027151146243209266380791432387577805615993159071951563530940947055705999720122628515507946786616416380740488637754203744387641273856871903947059150339394936559337406664466718358217519090365270130418603547460834380717911380280488098230326002883487474751826819868947569679844470030835077050709752313661495699328189778486175485183605004346358698704672098381534673935958225094793405049832397867171640229685774149759527493956190048304912090355032684501006001713765040591639805324690016812978671190023954751558611261940149500961888825635066188466495096938323707593655347585003232858758578248668378065757753232271192544427051968194252233524729435254721175012896551314310896659088991588495681877058548973243368202250456553458430602216070033063860155377683804593841451425244945372473969916002499176677519241833163615746974779130260547582648476184726493462492698894449336216126695271183180697896439225684050054599543979303769677985635059996153547624213559665551148264365888056141494015392872033578019408621799426640726877931320475452473761283888205203616642861698368071426323539240916489986732137495104261628202590750286151613249623639403315725783198777448476636127584217181933358500009839452673674517792191405821782435973910853796448718614728739816565677678248568211109894471526331424913965391306504135160579728961698606830129873196460500637073831773004249664757108504611644080845453881471349567911122457164346384779977666752533047752367530502831530579613611485232243739441628611500391732305855837256918943133710884513736034097687194895122484431458702126731345219650581221143375149578700277903990774546249617642578253597520684660306179339784489781965110846212134641167789921910433309170266852905577429293115426867233626851654577579934184617742653631730703718884942102081588227486549566960098553092861352847067980518585337377329702467266761950852011710381819937465491016791434359863631965841917468432333213590217363933662993135534779458729226024116449516847896364523312543687347754241948666505444661528653)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2535602251470432558085212907188,93546631791827075241932311308665281894123337819881,37635303532075701675756,51428270719527079854246072493124310965656327471231735080298227,2248670961509706490331322045985120718825209,1125473186451626883978036085197965059662990455236404989,686226827153262230862872478018343758871698443425649315594446776062,34015257187777038962026897552730996862106148511876442589203566744041629439,6277847115846995291340008593888355044556281431375215994625,309521760077484979773548290,227303882646116099047171843,499298908349729660140627716,264786191134557596234950405,301054999191141112865400582,309513495017302269079627527,51427804804960407880055087998430589388687683163609554954364680,454574852247034997724981001,1257898213499882300444222695178,1267796893239991584389442709259,673073237336756724704794014420487313174236003991595614341966276364,10385831787685474004658636735686413,9817805463237877547547047186704142,10142413177600879592720896381069071,8276074915343750101992632363329296,10142413177598518121249085675251473,10142403264407387126731452154259218,51428123552063574950606864359929001108918441925115230446561043,3451190793140617548420663429777310831804580257672536306219344187402004,421287938615798040578694266342867995336025138746234802871891863317,1687995941230438491508758184188582866757398,307601009191598552032817091004143991047259615386517760866729026053673113036567,17039816640556232254009918674562183241630754584,11062389331387492655402693179588931706115893017,340173277391804101095701795360573594207439457771145656665629076379650794661658,766340952180139325192328657566542298649890338226186013,224887063754246604967487264,6277865081356363031977419350631506249162949021317857683233,153549960592523462425421603,4090226434055945436083524839205,3451292827079181851364742716218690090984890068197410461920355042076455,34015257187777038962026897552731062198979945828903743745747672720549816105,1693415217237803623514300417198781477168939,51428270743478170604705330143892162559260245545984229761230639,3451292827079255438093122479737674758545638814460779241462075909089074,104453772287166345477532510478851686482644635856070662020508637696130440932983022962274774558512916318,2535592584786602444880757041042,231611567839647675607662953168972074701587732386238417891739150905811659925420,421300193038749806369000507508906425919939881760362898127437834230,1043089251698100461746108393971747733278393822558184929767648833415988436196949885310723303423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 326206865264062593205475366005362388971729494306836463258562529968880649626838116237013523898432584693509795913242356088148233025334316104119284361702493831985120113981425284203255075897010659785236049720370330490129387889441002974109193097489104814415127276490537708762043519885679049799749967083507908573857592346371266906162018980877129850939259230676962948478752888940671793230579951671549034869661136706806519860773654574483755587197345870619516119735547574353795120592555336707937994064708939267839650504603156430299515759983260848452710132277855988363130951361375077893777559912681913316638038381551664886519481611313046601920064199040215769030404272047415304364213644769550526346546312067870902511660763148401896789407468613685989567879406210396946586756655696650872570141406176688188718405149090171061257287224615138639149225015303837793034375336873484260132896300811134122858059768086434241598090535781399714812700073337036640435335444966127962388132654658594991015593903788016010761657320191345645097024828943850695039101962599570220716891815001951297284420922603877921260633375016511899494641046322312730981918134744044827389476608535924645140928048083290423651738409391936459951933669008634195676367667190644726750993457188524535701016369443815716227785323710509181970641248129261617066453908304929596972192750460670489013899261498186486314482893869137272277892367715568275444981056443875298195880671330104497019426339808664315531912585135529551710007586332140999835915220925883684519323450331367519116636475358597830713861629241193631365600565876247523507440647246202125903763140332251703543732673477317699114002011555912341746767735162816720585898294247902786214820814311225652268085416300427284306581972530553299124028428847939927607843277801790476035356037736806967569568019897126216334449002797795068303845279741436147897009142027769917610668273758354090682054402376102846359865507362140027683843317702158364704840652702668944905119334596019502797128679069507996262625693814648050938196676899286203203996984394513124719234361788914020305481467919000262450297897213993326591525772041181097689732677702829763200996418651923294244312735157958139868591605314750997189350174638496902082635423336618031206412533648406111255675442228958328483934683038536234402101122144657733584954490523716235493422275690815995887524952979630245224252193190822315519887589845731114830048745850110968669257778677804021998627078804051657852698180087541588886279164183138361096222449356251327781429071261301012462199388489072002252425219809486628586321377513231554113106724154950994771501430241933140819068971710008804139448904916726292960236560119156063270153293475635722756366813153340496453281876535655028019092075729775028888456733997120965933264594661418831909626484715481622506828553315119524892326540035294133238700367562786880994465064924405136109820986909445185091490710882466484391750823380158733450234404324043036486338431587892)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428270716538310433168402284969901213454551017238647876757527,1911606724244071301171686975635,51427755735171546639074728766514255207182773326659741296240901,2297546656735018200278089287692863010509999571981286110228900085959165244735891727,2268149173217337386396398954834,37488107906035926083947,6277865076605768988804310213298716667367760305846828280177,51428123567026428713600649766781165981407269157921389416950132,51428123576009915240947202145410125775140457418291621903346037,990997967031793349747849849815567937874294,29856974723800339790458168640317815,20771713132876960277848583381494139,3451190793140617548420663429711975950713432076090754722207626292308349,28272788620083786825716039378794879661700361712048877445219957773534898558,2047303561842684755108614097231221586864515,37488252056408374028678,37488252021224001939849,373576969978889217601350026,1267801731894731082500184091020,307094019379952797156551080,93544713889625717326999089594978882400298466683309,421300193038797696854652566535730124264538328922350977127936305658,302263777436686603323943419,1897367386306396105121463621059504403793853395088924088173643563906283758820731391]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 83097833862138507104509554349849096273045819194381207676446466940784202469171334637550073842292749267234445735950768769189381663805941050308768599378387540239408555570427197096751575559715098720270433979811775637946875968040917111184436131299462570498527647054134698841477132366285610386138014509456241035752921237671412242804388915589157745424662069322882869970932010593030495313048537747713512788441198974464915128797775760048297637108909227845630679129313222292066284496480385164535618950561595963139097652054699139908964580478568226579061475964948181683070425324398717075988162442588435065040263642254340964556824803497727369819227985812102699629940843774277245743541592696629351411659307990500732890251249087696501946111315670117009078340680014088705564210372577186405951961653628487406442629645900611046341494315121974753971918190938300994557118783644105307154458813995333773769618801319923108710508267863223329544374531115584298538892939835825940837406594610897017051625387700789011640452500298952422174018511395001574934329255467503849356693228446104541482058137318645721618680745876369744651183904475080605805018147484295973200936851623638374098199885783633957103340582210369938641585105708257052583008710140855585163937848443163021482798966675174804745520394393568590035799052455186830248275362033021090060093465157565417461569113076392840061005806862240116546022148223165851802716527344424446602997631994291121587232915678319109687003576849571370807112077624386688610323305060533778158270187921888417096361638770165985673801662698462524457873812718361177152616886508959955407063079958439221142545061670570761294947595304753402289959353730666796526319628401715750967629182056702428528853918892983219865112406132473471573124080381461872971602329273817904124155652391250327292890251485740266363994902675779684548656869913805782244421180741060400055414464858848628210378024654474595260044346663034402937312976862589291642309494223863679833478703815937630205156878233195499222103541877490242152778760734182247636749971856547945353554778826979823381711424396360757651468698486806749900835935054359359313681738161499877566733151541615814604144434955098025980334439647416986105585615318972830642189373220865608289856382852530832217290586666559410814281017978648628112197171124756289384210325420197398217917161165899609542022322365467949646843003676612397293425318549476216826190739949078672309684539756771934520306603817466191738263022764475944660137977040552376575012560535478149439978408530351488069539476625736429486034292902402745469582948109434706257449448059530841084124889548311858228631804222293785931530026671550415847590237634620549404337067415564542433197438043967044861035688667740935533369285298456351331278859042015727602137824008044886594536798214779584930738172099542644293071796758568648909651361165879580163857284625462337713881111681075647454214965336205787241969074865897621147666870271157226570025)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277847111461732154010549798090488331986162328116215032479,110348280337824833009084591246181799307020939504290,36602375751213432482609,25070296340731054747410672606915379,5575817935491843236355562104695239309575990068,11419032457229701822143443554074570603894287168,2535602259293131225971037612865,2248670961509864946656350574660313175960393,766338759124660494394879825827916694953311174818933580,265991427100954327108987725,299849024291916392299146063,766340951912508604738478239806452318983485110569282385,28272154977407938956662075913977207951707318262062363661104923250989935442,3723878398533872721526152506196,231612340687011471050998563089363520801963078393577554266974363456786547485541,766334374129192001667652223392757688678730110592232294,3451268142100071586105496504868807581400879445864685117133334202690409,51428123614922396424085473136868115047036923146310731150273386,309522645665344290794285931,2535534551182010454859167214444,154206675261193696308501428277889608646,158853131328091180309903112977918733258,299840464822610166902303691,336095397918854265183120333,20447016290455841378974566117944271,2367221859996695764190116359121,2297839181240535336194228267986,298640689669089370341256148,1012776038514733411409505824699997196430294,93546676393317472303138968209290774360292593118167,1372178030095919432084833139194510875667423,51428000964390004223080876068044657829410924199283389384502240,290175256371651340632730604,253903156500141167429844377892826786801,12716840905505779679404945289338969620476865662100173025581248057295531851950324843549642183814141,28272909941490900621560223682153626715910222032895974627013129719090916351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52479451235143846168372782001158255764132367647011952609441297531797814214616765674073716442404555409813827631786121268664176391933330025127617192112162831719600472064433039876146917208917523417889971098685929994389395115624833445961784762333006678035034238785605272882195162611838373227477510181728289789772500359302488455412005161526017164336906966282597235240561678975448856997119657012607944017109355642680442114184282213902736251133844308525755958947165570339017504080844685044026914574811256353477082081140270965541216256106378692543129635329168256267498367306516969447813662586570173080957317073530807884566944964994565134881442416754636621948471454377940340244001687331997846500255263893052803108076942746317662147483199975638455699101746546944179052082516334592133215350397378227823281991553026837858031563063274616411833914858670989051018219152395049084571583832501667559192762883162209429185691319491740601140090356790956030587559262103504803703928859175619317528232570590769338069093172007477524532953910322008960526252106551919578930092484573410089951034049757990309225604651647861830429401248359941851032725833662669703750957897644827871677414447985340444054580964353413376999901210971494573811567153364573915382200531815460749103813188004795660865005292821397331985110451092390212261684659857225189061343090602465656367851912752941063477929103652771861400328182333952900645713238480523988567993632275412424834741530436537565620867446633353379520916636079475502382980162075008826422547858648697391793537862155252169276267299219081233507194575559656454584542700193902506181026195795514950177703020192656706780613674960012290896418059964130774927491851876425062822820353545865058512789552403561732601045512621424012745576786117382156696033774274586491295623064065706174018394256100068599326716605717019633869619107174591118239408419251053694677913353603114754507567938751727607717871653838418864815182556307336451222059800897728244767955872400560504099978784942592727540657821444313136149484495982525811445366497583248691346444036987903135869419000144827827797776510608079057786667431559514136283606637622269538515490957833967859623814372312446878354899406797639198680899223925437392512614635952963105441913801987491254893735531545932183737004958276600001887109619005750123136012238513178891519070010189998063488152963549015488286790415173513640276194166476787104023074091589759186217368720679638994605192620950349543904252957140678598756263506499406389775107151071873203286070415417685250678960130121346153075651734036396597410837117745616710989336711443030079198808100490466293068658831811270480297305950169048916462211080748174568311113957225645084179252384057178465978618633811292208862831199041252642927561352227367073560845872179796169582983237215367509763968891635705636917377076580835235867206326881766293290633071243963997358583191511059956555939416779640773370589105680281532762919435644943468989)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [270826244305052601908145154,51428270743471957304844473778532996497094200858110498115562526,6277847112922341723419227128935449850260796608987927030819,6277847120231277195880732204656031286521578132804275153999,307103759801312864211086418,11419032457229701782517272743021740050137623639,2416739461273719729719708134488,183777976257538223505943641,256314706512429849740225626,2069076316738061162920179743847679442431069,550802340579949393653063058530078807986977064938450023,2535592585820304712929216015464,1263279692931679371526087973231215791352937,27451890065298370505834,4120126806536247858195156675692,2535602258554342583554009771118,280497946928776286155484271,276877220794718876200479856,85080734143383199721626390246577941620,1350402616338675437877422097699664854396024,85080734143412216007620714575462935673,2535592585820268668738229021821,377257187873421575842309011674529962759193400451363099620969240850928951831689,231605493574929129553732611881480907935202003414681205534973018929265772997779,3451281304327964717220650783297638230432397859282690151560375996656801,309513494981273472060664996,686226827153262230863006347843023441243877824406864911802523692199,3723878399419406447471489756328,206045106644333874438592155339918716073,766333278136817475342483924618295112865440341475863723,3109856503562993133414639053997,766340952358409173833805267317071243766725050858089647,274495966981184685871136544758338825394,37635411631660360903859,2535573241531235180188105878745,766333278315266993073694789873904170996378499854773470,80425433767252653926292993715573763303,102674415291250860762730781932297049032280563657993,2535592580064145857029725793554,20771574470293639006304644411960595,51427927428556594466617143496239680622210199994661530615819561,23204007592447390921342438517288235,766340951912508604738478239810080572181854894857530740,51428270749467039028455247595569888367573931186071458526145948,6277865080625032334047109517242810707798328902212006587813,511803344077214390394445744667264605343528441668489850079494221222,4169522296563736190896690572711,3451292826878314589846788976098122292908549050098425916973014666587628,3451292825271376545577933341485832925554492449719740760098510466330111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 134491747244569867734290307052892858191118041100301228244329231236154091560190084001442575001481791914504495198900222954770333953352932185563100121464717945024841147685131405988580703763087440116546205720192925203161233946816133696025969867539627852780446826917107813940126666304706710180594258740832349745446457837994768670243388565777063526361696542894538312207545515126551136319082260897577564993546474678756441682425849164180319125972925252483481421820329369393742412776059017728349866540213904326629323697092450028504179084105498343066366828981664500360373464536603579922143975123676697298060474412472203093161186803281171034175588411431810134355520264471758950373339080387554613285226416394370257273669870077519425501962263513060221288668900090813045000287945124001343819694831031002896603368340009321345177726050542683829836284752931136826691996314318223043886586768212619632065260231556906531998318261576609407371422840954471910979566194662209437864887439183976370362736815057535109578156575206206020647030334798539719722792712406304103310322298879576330602131923164399372033270576744192676237351544107066891915781953687766567235018286628974613848062534124121207095980555282621498805307920225785320476768264558458431784087156929007985052637576418598368371103429855227265709379908882481345158549590882617782922906004565839179824125272041156345733118348439757703934750948716467275057095301528497216432323270283371439250799102818415587449498929837541100618378556597841840947760091387191372467157797697660698980077540269179138391846291070946983973464961678774679147977327881845441302396211296834081895056966945723414309103065511699084016073587231959391239723688669306706137725110318993984991988175221771003750996874646403633329709511022270773991382393761759182924661370016574393502953287445887192916543667732745586607936929889928439259504241211652721109488184236304398164971559763536672416509129905139001323275002898418518379865865827765821881974766646057884895273502835800960547367073600040106314466090972187176081065504484599915144111651515688869818482082278455446597748094304866766379889107092244909271049354491099018790188676039101443023025328743914371680089286811764638381363039596827880149993937687401417256727266320820941178633086971612372361239213873356462598330236475196875620137920375180236608439927599837253062471506588449980627207217498570419757669179435460044056438749037116887450404041932880871908058339592670504999792801561015468401472892262351344898019248097963979837399515721612368853504339193728062106763155165072562229635868514734735313927968737818634832327402674343757795034561821908676171033975023147884184800320739582438893939687456557726206238466064327516378320595017984289227495517547172750680002912363080906616038088967597971114854971475888098618199529558756260068048468354517170194543347607992522042903518669568255977040580995628013742629922329034159446180049770341240941103819544587925028252484425519106435306883603410106064334453798111985616965165087191323591924966756066)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [114321883860980586859363558275951439456,3451190793140617557404515421839647164036174076784932162668073512119949,309518217960358054099693217,25232248552812557963737163645890210,6277787238488326728103702594854653316823402111740073619277,93547479394373843891725119134271077394369916317519,766325604004232747690048693418010041858947356565057361,1897355630921327619670294417754187222680190850321338270566478136609147633360318366,93547211785431461524247420705651805614031844552660,18824057038719933631408865756590037,421297581519249564944738382974807103982615676717993868566967234559]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1548843680106347420008963255822482440293832914097875325442966904921913456148181454350735565489215435410554192998082139646035887102385272420749332233857269706838813705262818984600120882694399084781284486719522857011898669327703731681830742949794809234444287372481861874265403440677271281836084045556887792368487267205888346459609285319677075441959039784251039532535560376061795518522287688267805892677594620424286921172604294973501287828038483449064294033581000740310011448273588584448207264935012853499637497796332479704811318964617713288374070128185864950454848094917727741298437090341366847088605698275310966618346211819784071108654527929480219185891740431106689181783126949874545988930405194173256330011738486104807925190627787032487561798742850885770923617187739839579662543580467753813598664652601176820033599756844123835265569070124790904405800673211067384587385673265391888643154296320405999052933508246913570984548987490118480710808576765325440474404865021634683959915435736888931053725378341985364849964434955050287334516139674289137647339030249877215893160439069715758785696612123725139247261756832967752146687744751382966265279708098748881035635617439982167810933154602712020428884891052856040493496447282404605852726824328668446254817375238594092928278613509602943038060743633562258979534424183964432781926319298785341644808496375907967283122357171784086706834642107210418927072695181841896872641162008054818626729297299787546485388061210479046310293445393064709710547805282475071578874327430689319603746528752465039839550993830716895802691109874396662146498123890000232114125200072227929530495270084678234437330585896771331296347273433182159498464470398439254304329166848611606137501775127432066046677698552408864532410333220672609579661164047272267202698935517251080172031670877112245167414020928504665523653867369530490267435267562150747089192733900449588817925058038877053162538485042954791222872171961465077348687837816446359370847783256581608072631898334813141136012811364112617268216465751895158687560229075152659938833183039754375753844730456274251484995871197037226155738245132993326551248021050446005734183273011176476915502315297911560143160212952119394914700995385913490905278779490998183326009128318311633280280403710368925972166444138628558390231961049577519876846206531239691081355672933792945701377518205810970804053465201662985630315904386511060845638466478884388759567137166256504310526513133586486756227394355845430548795806711963884738775337963668795458283412900557585047849440303065651072317154100303793706854124077601428542904699861332750063662241485773102516773298989705291084205050675392103399662669636472888560048303880368553346051269147093998498770447533380446576637180768508219646659270734266935376394655131749663060848649589457661861133941475150312912)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [903974209010588070967430214778590519933714138139242746,278652986882269503176997940467490854786240789881895620839967520232275585052924,274495966981121821580888586054073069844,11419206686454187935572911865509433113245528367,6277823172431001843117427722232328940100400287625292165424,10385792145795528748373012304933169,51428270743473418806481803351411908010446534980887244023673140,25560134925548113881737072573583491337828513900024770299858149148892294731811326177610,22717259503954093588206726867988811,46051902816579782207313111776676020834658565965906359921714272215081627980,1257898209957062497617536921933,28272154977407938956662074817583300224441616252992014234462122882296394081,2337507670653596796545680421226,6277865060527511324024285190086828865570328562538013667749,28272990816393785946928830023288124484492274348413515791205421214661489133,231605493574925836535871824427046104717352589044512083701652879211285961159167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 259432615757053919675041482527104347279104571498405518663639012065646252151524044312960149088165734034859908087949678186581474268005533151674212862326268987202191319359173625855223599291271248861218417985881519951779426682548689846064055250343102779620628914377371876940183951902914069191745506104967112405233164506105110631148043556461847349006149353893499925502412292310061848812327822677782793637804076986204686694775159219334275650917444241156533842841278103075532240518043997805894229700098426131379966466748655586858842399703772532459010493805767967111475179958958164099748577652774985922864171199893401181962597334523916663024833417502225421599290493148962577452369314556242830048384923932273347619494874540543899320408314974610101254236182526660703177069100588879927150134400171551281597801212408971133088366192815209674416231281371520343334998546404061126798020536311930429134490944373105884266413508955237422098584189498239443834199179917558765590541537623341695363132752789738096268976951114087539828842567366108754911792408934841524694064046327996511002159365273856229523454394517576601931242808983000760848227616602901848746142054769976467177478616994777353479868106004218477152883387898574837170783608616406938879017467438794707392954170755432290454478138891791964035805448293983787342334397466204448222046211620086353455114367343786259037413371196287487075409751013007368931714062251590063577730366632479719424441553329287707962631620700720662451672082140818790925066371792785986476882850948262524556386315537188306540295620041198348608039020981658817595795147481088760990793703902804252716500125390427115954363690653184367211222490764019749193185440038480579132207652380478594970403408733448566686392588120131361696448646186686066130616931180298832402339705532240199403620954740816684162077272557442525784009050557410341070886146984432334531961801277051218720069575813303721807884039546436764359235722956700244743159381383857380717442303472310855385415401305358160302436635067687535035442151121604942966162892652548958269830401034870354553706293266481342258806760654653651664786746734283134011196288462513937496153838074563684088567218119464491396548705899027476208553481532010487970152664497267519281551228798697945686181026230028976108260234945836493596370570484311336949095462022681137540601311198186758053183380470413456985728692311355572534593404185093284272264187020402851763793365328698997449555629852656417698037671189486945617766058010997181246503227726385841676412007191760714874033858122616121136849935548791924313864737135963086705071162807505567703329045557761545559037020086326333630082458791317488782539715174382521344937844146633444188918954353452586968200489431151560075413638789010794628770388902726381894677036278736452179027876574684701535119146443471486750260920868994)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3763488853013203726672420581958,3451190793140617548420663429880766642100224673455934239530162516603538,766340949771424722170689832105126784939455496012051103,93544713889625717894936281147722424054778019853158,93544713889625717894936281147426699552506921759617,6277679482337803313113645180188454980828781446951821783944,3083080189347881312795296788329710410339349223032443011923192977981139905669805033,10480827262463578747614064160797638260318333351598646635944048050369393924698081454950275424760814,34788252880651520743980541275640675464832424156759895879551877604895929343]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5547004214537301312313890483499740040409435080176672295050341539738490213119295188374364446270464986578386471294772043678788697428591594140352901881292438204331765400494866469249530203166609889138684874548192251186096993122989537499908520805571509697993105633828172798234327753765863758612383268825188188510055014169308017831723173973844288101523148171243074779011917583657031344982783015395473481952685903868191761791829632603628355372214258352731888009175196242831019965370587736322533517408936429793084775590789728491207618088857824937120729522131885587735430172652110960321319574210253926474013727803260778840667767338582265636375405490833279029335018755798287806865031040818308726372197762183417477123841003985665116187528236888056315503838522584975716201140946240437506609850848661032937975314053905279498729627210743366271773293829164405518538635623854374570886370211533657445296581002001216636239737145930424154384694238783677876551036939774216384234548133648940321226123957160057847464517999034595005076329229281319006959990628348215600499816574488988526916901779540877327797268856968554706936818732977247301024530126259800374718445977843218501649955137148866818345082077538205637840454486842822617068723483840420315080249457386799003856261184029558198180536376540039021300577035270618143972122245076869525971658735796242866205885308371275146337520640126184724166476308268439490196696396488630997725553381925508351554853277081929566686986996620215809011281758377466832789467325168621578235848308892565165998650977678088201195829496905786561042586279855660028758678183867100546249420904496235075843885364671610851733735398515360841705557584948956270402336193591952735970029363693150474179339131250145775047132116803750040507853467299496230288463513674537217629523340082199312051602142737564588831573242371013979378965408722310505107401159124277703830141429952895352435778860333105415019130543998499528599295704365676773224074471328603666388116777868477394729219653939870628485636775382518586678109804034604889920845625249730651551403417790365354902755782441837749022545994251865650227359687870159128618694613254068048632938485217978782637178213795197643605713384742493643447215786034777120772512867835722268030242440665585275311585756621720306604166045614765264753865099532703715349318238671004897221187948401003822757473537026204145377351645818096639721721902363087212251177627687430724298041096122872104619296909888085760390376593665995832407102551764868105811702209604036835118897032999016239584670822644723577983375223771254439148618313486456470682446415341582861979603715986913164103157731317399920985762735646510942681321680686287322960945457652533426574697356534092483169373710589503799201165765255179598979461431086298205083718195463469076523093028966054032307440083428959748206172772201555617224130694072)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419032457229701891471714007254235782533493995,528176726389724575761953505603520090125551,2416735833167969238120587769073,85080409565408413800796561580231374068,22717170368644487545941054642730257,265991427100954293017687329,10304702135973716342882254030091598,11419032457229701891468085754055865998245246351,93544713911406447996206417632556470195741833704851,6277862078334669251945006453722223252214534893686995957143,11419032457229701891468085458331341734497465754,3050435389646270299072333755803,3723878398533530386368936195484,421300393734365838165805398118033101534335298448771192174453077435,2327554577443941059139283236339,2535592584786602453675776194036,93544713889625717894906556074651576545079935251957,2535609513438434796097339110903,309522645521213711971759608,81853548083145201968670789012829544589215136167423]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1149333098006968280490347983372357826885689417177650189114366263590608988801177483771880547045481132942322658387003688044046932612662965560625608973274132475045433236387042939615915209647055792562976760914539906206540842298826317933758306900904005426442901442482403580464287927115772378502171014376096030307236343546944693539297792290739124818065898810799205763179430436742753219684900940599615991592942170871691892647799508743496188161282166093511321696488918228326836334932680433031235118130801289096253974151180332884516917233480620944940473824675015717925600360441013051293376930429598010372156177007098717485781666016035114052321509613162171207630496294846861423830073876502913011121176226247956226594099403936430936332201724119470953964003848025214141343249574526138564347374168578129570386690126275477554157632915778028775244767039021991625046744592564368241274815727401226742375409535199520916531763492646550727747506991917306791510456870684637049912613423248011953842120919802456089084904788074527154080020549265252295508932702279268680043438552091304808095216823871417874685671507171193220218281625289104649997848196379334388023485311415764451298065858660074668951058292478856659869975580320176180099978910414357639587994401979480395639445244996341062704337878651178699470685852369169410495693950012034907081828564971602528883594861242097695412715254006755178821088224636409192374898014179635496429888594202081199149142796720606928779401039810848976528552134521320617757724496880770754484224818521454584005133852034525317953839632626057928408299544925165720768886786722184358041743902918254654277166251555122425158192555608645051948722456711713527280356696164661125664133438307870720778870436657874573636600237654700748970636945258976606126074940967146962839727526933269364900498394865658453818149851148958618372300998872722330109585794666422620687063816391848088915811261111400007385059702604377137974252219597046866207536309379164634095518892657577712747984258047591096144676045426813636287535442098146082570371778090735357565279272261739634161654531277245979128864463269533658783313540135190654549790296303010160579465193529458657494621461801741293136840020546265466533505980205590731505122470137309772768679936607244557570771149682566624452298849367551074376042642103219910285892355681910557717598656939619142028251146375894307334267883001778847902563109746836517012868742563540021540528170212505026145997597614363234723488063603050934707056534361738974556352381553189629299767415693592084883115945991661777088487197373104269591134405692205185613666614422203728956749987285143084590673464503933340568269948604621183715908580545378791798360467251499738630365492346294571656723531339001428467187371606937196736405385649671667082510869744632448273459687309348618086759037783984305801740139219860591945212865013127259374196340432771015374347536347491146214199225)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766334374619813840553196667532839237047244634587543067,51427804697197680465456747321974280017172375135113523290846748,51426750325299057038418232162425531602021012408369073081431581,93544713889625717894906565751666592280022447699486,93546319581394295813277654451694889827994663532063,766335836478393763061502481852213381541891873608971808,93546854799279060548233060980930286116062910363169,93544713889625717894985798748998475187812518213155,766334373014073069320437517474417512749296528479630884,766334373014056733108206972449826302169903218734544421,766335836478263094632604841482243445692638074615772710,766335836478426430168726891944705865504205323357271591,766334374887553451364461785601237792168278771652507176,11419032459223868423519458278459730960758224425,11419032457229701891477758636352308928407025194,93545249145624766343366860736036922855548813456939,93544713889625717894906556077012976060451941398060,766318296183813880995561423896516690684394218131437101,766333642263238067656747910223910823975452898158327342,93544713889625717894906556077603415985998722905647,93544713889625717894906565750780716218920161654320,51427829297943355734574752448597419019425818904284945628673586,766335834515715844741226456174664905156272144321492531,6277760304474964589111320963255473153598971482569388209716,766318296183813880995723663351792557025321175475435068,421299389324561330391757621260166729547580787075216579898371356222,766318296183824771360936587421937110883555903888832063,766335836522995253458563728135284818087188596620932672,766335835942979873659579072223027429868739908555126337,10029417137722560502978018020178986840364138664451100980804,766329988509166521129553641443797848927069231901980229,766329988509144741728842705597220320048386538456102470,51428246187627267203700506436708965169775186136474131650459208,51427412378339218797909007584567323019407393344531500348356169,6277679483068732548635038024625286211128124244585671439946,6277808190575888728693450600757606581132518368912721983051,93546141175432707730571619334564949688358639384140,766338757518968725816961633021926022650345964610926157,6277808190575888728693450600826937267961471636663380096591,421296577084775439688740269109305745819895434817855705542947124816,51427535013902179274333370194476951669609474046640897530410577,6277823168044891103238541658351179150532041581841161270866,421287938615798044598359161114845506480741845775788267747491853907,6277805210575165286356610628106208795488286183145606624853,51427804804960407880055087998998496857589929935480077990377046,51427804822912032268383116557988185678117470818883078278493783,11419032457229701891468085458835903224854492760,421287938615798044598359161114845019702908939693654967005349033561,6277787238488326728109020237103582378284362200400056956507,51427706617482334208548166141614981084292526468555892705343068,766334007638647400382477401715532865507048354529818205,6277679483799483367300489483727128627486301783210656675422,766338757518979617511321393513499509734873639603811935,6277679482337803313111651013676223951249030093220069783136,766335835942979871000960821376366470697734209984149090,51427804804962966399988339304043783875275928708387092647261795,51427927422555301628694766019872850268994000120722193613469285,766338757518990507876615397703244778100320298882971238,3451190793140617581349758247852799767582263747388554995852870523434599,6277823170604124703896995271982470508573710208647820621416,6277805197420535475004274119611069178184984185555421378153,3723878398533818651929459996298,3451190793140617581349758247852818380993520417746215762357526851761805,421287938615798044598359161114845182289035791119895445228979631758,10004897209068706281244284467744581893574407327813599639183,9735177993876309842173215390966127477257509242309285656208,83767923236482205915937885713647452538361717888674985296672403,421287938615798044598359161114846724019605455062489857230967813780,10004897209068706281244284467744581895198135177048176866965,421287938615798044598359161116176276613170976604344708930546841238,28272154977407939226417219566410233729260376409553356078649615890472744599,421287938615798044598359161114845506847208366507032855698471007896,421287938615798044598359161114846723910642550136838423553893906074,421287938615798044598359161114845506966067540110420946681138132635,51426750319311284741010639784527187990670951422576985094534813,307606752293808921132822488755974804269492468818087577495627398115650200975009,3451190793140617581349758247869161905438395508306709140424913937774244,51426750319311284741010639784527187990673312605818419917141670,4152253074679814326423318682562137969490465320331027061984719304177320,231605493574925838142809862688033080768574412082986626984999594963020708853418,81960117936690841855953178359763614895133939829716293260818091,150207160177325538502807450779992883599776077411264794233380183165731982960896985098925740,5621570168039524195232671004804709836343757591829485262350484788524718,421287938615798044598359161114846723900748697392243594045934057136,528176724523742892225999826558589919180468,3451190793140617581349758247852811734123245984746048806001547095586485,3451190793140617581349758247852811730634245630763069050022744241092282,1263115496426977157744792066558083333660559744082567791272279143609504202231631100755994359484,2786652440900351852510954993111754944367970200271137666428999486544228133428672193,13738402509361505283302377869651502542936487619,3451190793140617581349758247852814390956347640775776798452035505764037,18421798565158431819317093642528166484890040010,2535609513290716679941075220171,37783454024602115389132,766338759659878379159614840660403519668584526602712788,81853548197502012274909791019267972468984192710360,148888627443287424520563496304080762588,26861197825991664908001,309522645665344293210207970,766318296183813880995155755891357513951869408673937123,276876482906941517497284325,280504588657459513487668966,461828406966557793710749415,3763488853160849721467804202728,3070233959382329738054484145897,51428270719527079854224291763023120058542638343123416122799851,421287938615798044598359161114846724009692262160517772755497432814,164842852383184686497463024529152030447,696981374102783355931824569079836967974640,3050430545678850488929169848050,3763492480380958365525487564531,22068222378502171834438304798095092,11419337386787721847617069911067638701655340793,51427804804953100148860981499101316358429763045770755940169466,51427902869705958151989582519236543499488151347221791826654977,3763488853161065929439658784514,4326845520656268923980413987242305988397315936,2080014540567569833150925644613477519570785,766338759659878379159614890178005091083795522567681891,6277847117308452327180514450954710036993606077979741796196,93546141175435366348822465995524120694057210361739,766318296183813880995074556919836603003910154031085460,3451190793140617581349758247863716058015146157944215714836244870870937,3451190793140617581349758247852811733311781200854183595415387567699867,3801447146244126621,3783299521305122719464814524319,170161873954822339850755721600625981346,17850550900183403722107629693613988,309521760131561158234912677,6277739348002674669082195808463477926400490433922762946470,766331816322898932927817441761233365403914850069264297,309520579377813059704043435,421295170670785543092172127069117425932807323834016210077135288241,301056327482821820817913778,309521759789221615857088436,766333278002964003490463570640013483842997031215183797,270830672550521378132670390,231605493574925838142809862688032634628411965972012663925273117921942656169912,51427927422555301539491785225750308185249555668960947153024953,27452034149688306284477,766335836478333873364924396682643827610983882403755967,51427927407601217946085968112550387194377087422075869427283904,51427657673417325780125567426714408744942255811549937173673921,6277802214497031874352623654007646597136488480091435055042,2535592584787124941598073862084,51427755765104927940747989109585276905831916533830814625314757,51428123608937181843806092961094474749155520427587936160462791,3109815400085126236027799713736,6277847115115664762194405375917715443525943807841991538634,2786652440900351852510954993111754944367970193624105221908886392132202163957282764,6277760300090236669666626902412999670161717479596390496205,4090256657201417734630576601039,680641837828534723941344348956077952317395,276875449727126210991503316,51426750325299057038418227509316131109081182478166738930644950,28272909954654937447988668588427308490122232022214918403506536313733396442,93546274979903898751922418143787771000222943426523,6277847115115664653299395338693785930680637987819699451868,309521760077473984657274847,766338759303180795511032878858361858020960669055465441,307102578777296004768020451,766329624471916239843569437937896966488724457121003492,2535592586705766480247299553253,3080097585292139445687642011622,2535592586705838449880407914472,766335836299906133705196471488696425454921357190379497,24989077542822864908524257444411370,6277823172431001843117427722232338611506957204658689816556,62478746394136387097333625545495721971,6277823168046006292952279810972108665900135006104595085302,64475022564176752030557602448761731065,766333278315266993073694789883575577553295533252425723,51428123608936451092987427509635372906739162286078108194191358,7870416797987228882221728076183551]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 113365411653523368794041806018537544821852363101376318141226627678960604622792219884526604892242710137284820304484609332044280848773146120505538259797196864933646469073677443671278503731618433449475007262938157719039592189452764473535246639272022783778589379286499290462033290784548517377719239133557573577815356318385526892752846581207627491243499950405456797979554194561404503324864663935524609781305924136241113835995464291044264465233718941386637308077139844168393859900317698962047337420041576772750246612287226503548643499537462255047890721236880839765777098850814516434734080282906530230015066111694337583814212682519097718072824806164535822071642629746593230476674359079410755000223516085679478294379665826043157898087803046864828470482024507456748278501679419433212142368514835290701308400205449648604336570914492780746699723405210445455640561986544512157650123679272676508494683865504130919482979804838477486242794127795173820022299051371579426839173245777281706538726145643646445518568576628136917764428471509750487619085268262351887284220482152399792915206439592591028113566171063343346089447915184740665400471862911711403900606141884664400637587814955766367492190259324280676812358758440784105905609998677632333491299013282665926032870986451468302882144977710121257819195836781913713653055380855669386060191533079462729721395496607023030942311668130806515039576442974988627629987642550247374539254051227424374362026333230391391547588932936080209228178088719882777087137145686199629328640371084327874804818134990279558460477342120244636388535519604022469368142444243544705244191672050679833953739810634210644853118578578049137398252455738543329964375894008632991923777808809807052882984357839263977543560192403094586279630719231333068068373817799421006446289209338384810293141738888670556766034653420527236637735224445965012502164522780176641892026723190850158283760238265458756623023935418711061794039042896830632279733915970409545795548889704039732416150687630958682588557659776530990236680515691206461758218310421660454285971891750144125045686679235198107711200547148615420592275448852403953833815589273640117490635074913779601063927866914607997629749523697839946909452210862720299600157579900425699904449119650414146844539093125296821294025955880516351912552601798019718995964424044136792068001381675628962195366135840291264827347020687910314182859608770538416485398310575815271819327388662351388792216758986823985633791623631989959810972229587205059745543210594758487713104341685379090054784229858795514786778612848746424603258899914445522534570617251838264886231008103515321696332195292827178896928994811714659077166210113050446665716307617151228013720372431542113638810743241241296069237199193931257722480151366168272635769385695744438245337575698320331488916106271886328748979183875381694076521343441965771096939967907600896313326442625933706295968547060484049475598988861559354758523750323116492061854180458046039998228019630681650242703543212064459840791962344928924246092711521639404514579586171512284584638637116448732547699480139699778482628817511974453882882254081087215122140329738025764590990008223900457421285812186748703406277838147995074252569586628933371713298426640895716804735028484286007043102943835964861977811878387367417755255873400604131149647776562145597040744316225778469881676115918717536200148761929603872647665008328811296493147870448570786120039866944293537135878889776774873250341787561931073748673817859397423590777798897572621039653257821319924165812055962039943003569743634007005880268009196052267330751328792086394940023737183871481608501806487311708291852578230023976818477475504395286938083504167939122997893491840779561)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277808203729626483015256530652007692635162010283324880900,33507709397909322960942432741177352,6277679483068732548635037537758316785776277328187201304610,421296577035843346936215538568369251313487148947129575172048566312,6277790243337075895436423586378898746625729181624963577897,93546810197788663486986768236315719981890778052789,28272154977407939226417219566410337182412621819567584168746647948967164088,231611678348552993628611018566878593941004243965330835345364462382090877810875,2693815559385141724338364528830,28272640300878780672575434170809684398725593783847316164993259616169507010,3451291178159660479810236481397366939069176413420466902419692613679299,3451274722712352777639713355529126382892148706474821324073828791761093,766332913118111170783207120041816986903724477126162637,10385792183277394244725372342646990,2297896008576269410524477962448,421297380308658147579277943200174094676561590232205895417546029265,6277739348002763893842391534387241477633755936559952443603,68697714047903646891481162340115259156244784036054,3070162632316232565382242416855,51427927419573839537506686406719958476274624100284160867186935,766338759660052608384100934292502904314242444356368644,28272154977407939226417219566410233719290111617215394007963493087819479301,6277823168044891114130236018181009874657090339369179822350,1556449671666068032389936657790437365400963502251648075203269243158875350539351963983038757141,25151356629110853625134670737815830,25152030183354346113871488442218776,3451269787403957906999598015419332901438142174927096745726838415178011,680643163324260101222610276660983555012894,224883521871146326923393312,421297581372121008805137752294676964540113725324000689417570629921,93547211720097247075427245392090437904165745604899,766333278136817475342483924627966519422357374873516324,6277847119135686185767319588679580649380817733015534188881,11419364577472439270839089791413497641913071954,10304702158945668765400359257487699,84416120086082918526285916394553653594,6277847119135686185767319588679580649380817664843396921832,6277865080990987628089211491815606501026970058458039466490,8296868221127210211402478300433200696211225087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 12957773914140509996638541350958213472774432420925612566291923907818120731514522795118810620348083583507760393151172087876565250521839508300215698117506638191142429789179420968830797448818274019934129333285457689103070405554915177481575355939093270692600714590606404251383553833528353024158324343672215401669290093739307167865243375955900447650014871485638222972998076869557721273160269742272138283914369493054668944016843045507752101730700085693105504997777471131013594972863629576849189590907078654386445761836622625188838787954202493662799805046490457214714812521644660569168984120817044540606608985001177378037490160960197060225434712111052514936156871764993536018268768246178031527866547623537645982669488439709846537211064692995357612482500719013728468366197354475101415410417185009665215860392780216142832800416174479508759523343595539058895421690318531268539660987157770981511147716510801444846450931489986696690607001730123494739072692271955349799489159403031230377411060536657856148547995589030520761065315433218969738190868896912443127196534573589094854386033868567807661129918087940288073361924685041499217267652991964090630715857258568740873987377776897249664965981828583134787393517084988322404383450044819005148898889963974161139740304590877141109033411423486671110149562637694931832842701853105364907100363642140281547123761220156103724876484668833700253163207562697681472613420079058700609282362326976061017531470129786422785725110328351620194202251675774756883926719003203752639400197896410200517676082850226018537653938993978763866521682351457124367364592977856912531948682650703543322711512383701546655106167347005536297393688999779722278856319787986692723773678510916260231874547882051265800793022677689919234601904981500562920472650305588647627546190533448601628256138789534547952897021245445552785727005493056936945190681375177879391933920670529655766622940851587409431649778000896366528303871081955788937936950558755943115718338703979702054184893724940935426753537310421571800543712344859363460387755508883587910529486768329475468896023204945206641591978796119010121913596993293430086333917443400034852342830704621743984917261728374774295870296016255989459540628185206936653498949576346176136758769359832258502435311715723630254211005450241386137267311153562945331169053239582874305562674041829731219929506412745699223125528263478162804128860442824338450142603817757972964575949830575093197440857789050154166106515308553813467240551368581770116159824227440413724745075323590620310621069794580629799078814234584758146361559150686492690903464368942849903033191391691242784091836858353719953552283519044787511043520609329015500834603395232368274392786156469771600211672230446231756794671236698468064750136089479881257776151372200156089135821390710565291270699548048986014498656493203657678508249380980542189469429806030611214068838839938539304723893256561585863916681435337831401587352925738820308823265630974697447794584866716800614126772395924647894918)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766318296183824771360936587421937110739440715812977166,93547211872543747456007677023682262033597904337443,766338392143559393090339467858063703443214957569423910,766318296183813880995074507396187302014306019680467495,2535573241531253212178801408552,3070196483124643542324197964329,301056327482821818400782892,51426750319311284741010639784527187976165612474632511115016749,2228549599660048146739699235557,51428000964389639472092408901172663817179868775820165230508777,62475994150050584765006887990127048054942528221052980228930284,93547211611202237038203315879244627652397885700845,6277679482337803313111650445768727240608849678684545563376,6277862067372158070338431535431897363044095221975441423091,766325604004232747690697730525326895312513668606212855,766335469140284731285395605393112026511933933133708135,22828256851947666293007810284172272495000117291368767971651406558371671977135512009585,204716203028529494919286453655259003766,6277679482337892526988791956144101186506630677353364143019,51426750319311284741010644439502807846798721886082344382413761,13738413403714483007401037203969615893919218628,421296576569856937226872377177513971449437170731993749657756842987,2282725273840780513767270263180859627380192297374134314446239745097346328604490751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 329351988354089612026910432375999225019476073434365602782726903909588039063637675842225371154305353584987650306044675658749653852669921816641765181322361164961088082882762574726383479969698389288378195127593126849472248464143397297897102660955854538073529284131114757037927698439148941307069862567609674550364382855716795835587402598906030856817247435887665992691442665448976043799094869323166042947018234788924850374808278045965345416336175675939725213989595614010198315162391559377643805473517734794502015525973756417124801698597358243298699944249304420960155497368639283433311498633175108554661168860737148094611605882758695079897730583224747895789669234523608366463099940883833555379258708088060963201171679451460997812365827562903424445848441355078776105221095804649151230037184102698707780308415491751298228439332351444640335839501402917396143833238809551964008923251139576145700347585776444305153538425846155371907141151698290396971854850767909293573056154821284628743373821980635088601006665141278145096864097057717993969022944830759178144640085354483169906039861551112436222979765688236690353379694938542243441898729779433959150040132818039620879594692093109390339077591858092442704620853916395729776487761422007911726197455572982146863082134215262312467829705310066303671961189749674611737997147916818824702743020970997198821903270757593913978226871117844827801202538637593879381666182378689003230758017097219068918294580926376859321129799560307753399381110244938333348843575459483396304790295795891554329765892655068954937158400990793491613244967492703522354654684663413984350293400862127331731848331848635077045143549083273400819179800619889792266513150988690886225931429988270530504331021053467624431978616953343051476289552841680628661136114426847193953042792724078083719976181115239413462627534756925541064732593183231285994467102653056047904705648948789006753147001465125803746289135151781669819148731657844384687088525037434091987442419186514622916169998160381558135537402878057285427240928979941142189688252502591596164528015484989488247686045284034476851269770607306256334950077990094602602252554038937665013650557618772462486989659685305424884593622924285296882670169454761586005103288273712782005332425256949018102908826856721481376375111987985365302547461319613631905237456899807255701203637617684260532783513805336441693042250286338179753631361031476002983649484511097461136576769921141841510088140888624216115568237304439756472186401224101733979744661566695243142102838098515967608811875351774859638804803859995657130598971002450912926255496283732770805196596307657387543744366900297360087545096363028116116802962724151192633184902812874217171804485603049281080313625623658519433691335915479908793860039476123275026409878482263501382699149892215970260280829935703005663645093736957519055462745839257698096700)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277727379401015637744717083212572953212643448817456659565,304684285785520988621421678,51427853853795354771212959366899120012801653222460995268918383,51427853865776745194051701490332928271409741417600330256235632,51427853865776745863112171729965058086131403856258028818283634,766334374619748501686125323726649703186744133058706547,93544713889625717894985798748998114871255026252921,766318296183813880995723722787426275159749715249478778,6277775271713589344925566490667013745191940826915942055037,766318296362241621984922973249531152189921810028313730,766334739995157834411854874647857882257499047041842307,766329988509166521129553641435333596725846411956337796,6277679483068732559525403399739290404084694879955091602565,51427780177269757362053679039799807898196517373237545538043016,6277775265867002938112509308145686685637348202736520674444,766334374129132107318451614612863901188480179927137422,51427780294009393208547758166241767280359268107772134491045007,766332912449088814827288425795745438724273631946751123,3451261559077530606406933041631522571570625576042265342299098202913941,51427853853794258644984961189710467249177116010196253319511192,51427853832845459550893131485908330439079013573101009667243163,340167534289593731995966185682587273482418236526380031970561504429261276462236,51427535058799509573138707841694149727026468067639902111939741,372367600248352166950616235,6277679483799572592062014113167741143020031932095142444204,18600019414466515304364423460591591375318465824,127328713150820676987197209976697121929381361911394851357748939470381537452597927339703593,2069081633649608550108137338416568274402602,51426750319311284741037870351845025829058395661003004044524844,421296175301320309566341570398915303075456826727124809293485194550,421287938615798044598359161114845182437605523599682933811090898231,430395450176852902573915450,28272154977407939226417219566410233729261512066023953883050530177384856900,6277757306934794191217254695342702344971427479980776766792,421293362840887991900375859179117208952294159992969957245363567946,6277772272711560459663137101025833067346457185219922771278,309521760167585559623286095,295011698492808666714127696,6899471035425478200974733384159922014730881489839955436151759753264900615806373684977340977940186592522747251,93544713889625717894956088188055590032417920269686,93544713889625717894906556077455878062206065458551,51427853737054257244664691401905930572363453549061320415264120,51427412453169929595522660820969684631113103410629091733683577,231608917191611254691059642049470132520491584724304884497413010343277867580794,93544713889625717894906556074946796472668953918843,93545516754567148710844559164656446837466017971580,7601944200990992551338396329172899514905560078108494445949,6277679482337803313111650364589566378839262885137158487422,3050435381234500951667375226241,3070218249840036750417498553730,766318296406843112381984219541065069796808697736215939,51428000985347572193154105714458812605571076705308148533443972,766328161632098076770804586967738191472094019488988549,6277787245796905410426748884673395832627772682253752483206,93544713889627047285270571055027591513048387829127,6277772272711560459663137101025865709376838551953114283400,28272896446706419313065395923739150991581660877311375840363721506977889674,51427510458053103285560419132171848899482054322035424673283467,85080734143377150074437397927974026636,340167534289593731995966185682587139656165651357569565370610794129640162213261,421287938615798044598359161116176276613177021233424767677910891918,628634167647020019387939238376692582390297567739669036986954825107,766339490143088102228706514321992829467136252706176404,766339489429464255875726573792849844742388684514803094,766338759927487321541982367876433709869187100883434903,766338027749420963384563384975731382278182136534416792,766318296406843112381984278964604806828046376582397337,6277817185387938689187445991626752057193633449726516280731,6277775276829647902410873806813005945556764779711733054876,6277775276829469496449285561827873659810583592819685211549,6277817170041859265000784805120605529484213302628634213790,6277817185387938689187445991567316423623289247715481238943,6277814187482705135953565127558664872104650472822588980640,421299389520726741181945715666296993821524603171404370566559710625,51428148134854338523186730210640489809773320973449578428120482,34093708813911246159268,766329988509144740399452341573778643743694262883466661,421287938615798044598359161114846723979986537511783419558791364007,6277775276828488225546266500904738284207700613849811402153,14929596692195906993150097472535980,766318296183813880995074507363537155407756658856050093,766318296183813880995074507363535974708029753272286639,766318296183813880995074507363537155407761058513173936,766318296183813880995074507365964156704117266931137969,766318296183813880995074507365964157316685981090725298,766318296183813880995074507363535679397970798078115251,766318296183813880995074507363535679452038180714823092,766318296183813880995074507363542172814038521829178805,470665730144184239341062196851186771028672888379731546083904929206,766318296183813880995074507363542173570746618689764791,766318296183813880995074507363542173570737822596742584,3855693661341157288681981516604922028266908119529492655573084001484217,7601944200990992551338396329172899514905506034912966000058,62275126894518210980564142728584373014230163925323054293237179,3451190793140617581349758247852811734528854542181806161944533189508540,421287938615798044598359161116176276563595345560444202620121923005,76737569292849123460441801559654856248814292463955685626232254,510157839519893184352781457232563183148262177556088127133649255871,82964454214352710778166904667476841478182197928101268429585856,421287938615798044598359161116840890611050136356690775146754784705,628634167647020019387939238376692582390286683864833080635625455042,447628666341687354750892628295383864464047316353795452705360461251,510157839519893184352781457232563183702862942081007335355496316356,3855693661341157288681981516604922030863125873439549497250670059240901,63078595916647706118335123774754954244164789710961513117367750,3451190793140617581349758247852824361139901401600226591429802267917767,18335834982583683899268487644042100048800790699617284452316916890348142451281369808328,6277679482337803313111650364341978376737570981154713812425,421287938615798044598359161116840890611050135323637065027861396938,3451190793140617581349758247869160575885603874790239433509023991512523,421287938615798044598359161114844776630925690957678618491954707916,51426750319311284741010639784689486862239641839990219788926413,28272154977407939226417219566410206498029174691060316273709563901073046990,28272154977407939226417219566410190147195111713458446514260922276898192848,28272154977407939226417219566410309957163351621311653612369083534794964433,679644808923977406694743283035970285389268565722315667522686926290,3451190793140617581349758247869160575885910926232385894316020849065427,28272154977407939226417219566410320815624333911999784092181748613584109012,510157839519893184352781457232563183395857439115691871069648862677,3451190793140617581349758247863716057609448490586885094550136156896726,510157839519893184352781457232563183118551616613239000536070274519,421287938615798044598359161116840890611004196290101703700057472472,516739857749178008521401333962792585455402464425726227272558853593,12283033731442825555417613702370409798581233295795913182180890648492275989034742564907546061618650,5567650274705222915643336974630670575158980219570757374103167532678619,19064335817168332300863285859100919642080027346765971602115952880184671038621250633180,34236113070874738835854508528811349434567943291759903799553929470798511581,231605493574925838142809862689129876106051465838436631342920216343683424632286,421287938615798044598359161116176276563653380198468198535993376223,510157839519893184352781457232563183732577129801315305840599219680,51428148089951160924350733153260829892522582777484676020190691,51427535058799509573138707841694149727025582623924364053462500,51427633117568614497625259588974009590560915396071955442843110,3451284598551887334155473742839630079387817481689528958423383336697319,82964454214352710778166904667476841492693440410634278541868522,766334374619884619285516222733239618965590442375527916,51427633153479901756294088658309620042291880887064086862773754,51427853832845459907743168946111805611451700898783667709951484,93544713889625717894906560915077617904388557651453,51427755738166528869375081572211063820737788896174813270654462,3451190793140617581349758247852794451157147585613929198712931662052863]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1078617764422671967067956322113415577534342543440639685248090084456696504088932652532292804962179706640264377439623723316687108470353180058001675595658736800179549207280259162904232897042311732139458882497851647714570897837361567329730854527776871432813309194330665176161534243154719876912098202706516072535001283413840138440994592393284299020474692503935010370201634075286863685669580111169844660685488976991129506411660181718462017977076104204881389134760575559518882618854818517633090164380050485930412828644419201199776988412582593513197591581687325701695484748774288258478188825060001010750902727237082990945677693064055494472183547443787881232366201151997448228894119959845975222961522051183500686031376047338689402614708110133915375046276008442877821303719088487359470784725414715006718486081367014099856717883534965106957635708247553920103411598868942000124599203108421957297087675746077975966835164675963473468433245397251473678508740387524876005080988746440401002010151384547493898207029684949054398865018261319915890972295088087074065039637450448383516223292845032047298072673193712174952028152266407568648271781628869836234891851085062372372522445940936369755260702139324865143636951907876913363845903671367647258239262021913548265383619482425474300576306321969353301239879489599134088256554420731666425089322130075472982507276434765238371980764891343599910784060282408075236585483563970786640214259308734453987957575373266496917566613920077745633309718904037168283112928049570155413854860665686453353672039393942586121368495956741039212478999388880260863355503639870920452601731343846510999379115101103052844229928358346472295841169579639593644782489214114675225631753213201420507710353510626461101523521856333424860212192323234231523630268039964418772562894561251129945865143997334685865958018965445209468280510105820851651707076844461409247390683533129847637452648928636435074304250060771736930234084933525379725911760448748532905389050481210630350722443814632908516948834635414130321489843586908810907489928454872127481258833333299284091468367926643808024321498266854068376664652067019384160020082401922501219370848239148374970080107861127961160829135133659392191990448153972842189834421557959469451116395040495598606405458849417967376026062554277101008794718079268424123735971812156533383439080511131601419089101641485187675090651782630142307248359653630569859314369854340474513659431129362523537227109260576848348070436676215256298976807317024200391253596749772178605762025162412667039044470311063641762079243746556861311792737103998605689554588711882580014385194829079887707354534779626903253638959537141853543327642573442614714484100865883437726573377140237780777133098070237704036463252090418306034555228015004356529091372840185160276680671122172008253858463083119131217629296226986676773665217032947820761461768016898517811024926243353943075244103111507971185328034276244836719571436903639212522102067994043512855798150900852200823862203575246448196638978444668660817942415746129803869276186179411524446440335305923443783013096013221406217497694888325205431514107862039563236550038189059024269260549993669818731341824264535614893126237611974769194439679056332765702184764390754830604467068458976306093964945549415721103225248079804715368297901593924192311340144526969515159075761013210649488125479875195371486234449579135867874598941953992224140472218631929550418471524057283476659665757409329273936638282909623609964990767257922881941122763621478782647343611425884924976697526710312516466973867695869)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2773248033166699943673446284800,51427804792990709470314993098910318077639587363634293822078481,3451190793944184689184199486221354023008955253810387178026829430013458,51428050022209166920478554924975678422346621675202255661710868,51427706662382222224421813663548355508022094066613235572162070,51426750325299057038418232162425531602021012138117911067115037,6277787250180652069860118244422561039285238958613511683614,3763491271455481086051918691872,3451281303524961594689128296227552908760818823924275576985644806061605,421295773395148783019622891417698279697458652604907177477232016936,51426750319311284741048759387830201718010674180556253411294761,51427755753132305635654419148976626334848546549878286974336556,51428172591910286549172230796463176946288811422819564603719216,51427535055814758077307123342298905796396041635659273809051185,3666974045718973515873800189414082146828066447177446014492780680068660,6277802211572913415421597535714362832192598636388985224765,1897312203365792466065898395149351214176047007720653509008092108022198042675527245,3451248391022942204581827489641984080982043899489344395381337409076831,6277775265866913713352314069069081888217473727730762006130,3451248393433349270970312902982157784621333369926583658915024619323004,766338759124660494394879934781147852053846086668140162,421291755265304633629897640582960570609118131613318763487432162949,3451190793140617581351585660291617932665876102141695150769688190271134,421287938615798044598359161116841052909970066212017491453928685228,421294969141393151610448724507145252934323176019306329073102765742,766329623133735407673722790652567513121832160357400383,51427633150486746313815639286102500183838034309473677891485631,766329623133735407673722790652567512977596026002489294,3451241805188063413168627331285803682879384064801484708300800440811476,1741446438968003262504464853436533699235200184200001908165252552314211544482436572202769730698417672632607633807715229543816861466604,205416839345442776129488953888318646493322694254973765474892260074220489827818136396906495]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 428329847053354797566511547180680535419568645872823321061742758311489222059434198305338032283746394963482903101164500490064834768318141397411669919143637683577411145168181233125794295730267253586462427378481057747972522384392400010025640996223088780386269753873661629348846327349032337873262584576896258282471311757322071083556336231337228924020714987066122136430240728233557747724515662461744515548531125532878653175660623739053988692038163170923851975130447455900856609378438476215704758054041116804630544850431340505316227927495294417482320304404459152086829174734750579731628211205371663682392109935902478316916662643558405070977565198398319179159291964886589733725053420281694665839339681017576219007757336575662165192791161827492512534995618133929263910576339655787505952630358727880531684728900363645986940156022417430949967864549956631549937642785179838943984663805607231299362850780412263098935268396150354745267950201926604174296297359148128941235896384932235366594905183995010543357580854454589268121141497045132815980346167466305604182480171875094202136197078807592183566264194914879384495754996185218842356532429466749825436060492638385779638967254111186633834670244800065296925294444055917408459433044738140122907772883978491318492390972459769431747815327761246617382814793170995464399534360610146793141834234120741341467748145149856065211164445823755434531036629530457963157474570934366264486818437532271947979867032460577643362241500636081044317892371379824628684331090652107441220226092272690225036446835896611559743657353975754254565154931622056037444326780375396802307773428400145417625340189966781947895761063592368077928690653714496238045650738184754097993800496464746858076250331436806357404572971519335778360331675867699525294568811742846669422574384884923233274311142586034877091321638087019344251302243609049235433149570064273599659353955511144515959741710934239701362836295517049442211344037113460161263959899163560431116897049502326014981536251674822292294269200397711352101118624065481915836451740055741781360109681907502693182284073912588665800254917426998187351377669468976033549769037681616325669385075679541384049148255078693279023395077658131513964646780553103953195104472336825514539430414652775086294348337406094352083213558635368069877537608539332915086949178963988958142009370731256547367401459907301407340209419254488234082838807369631258127878988028196096511871982594766415573663888395589646346222001448022646950544314266158962600597842063256194956419872356103133748932906431920489017059727400592586202209472227440815453614660024847886918867397940614217007794625221662033082778523876402205138062550452025214079082649098306734736803065305636651960047933958551170269843843664008562402541563231258021774570905744407630949885377109937638166637264902770509351074395600637291712070222803465850548016375471313341103384561746001131409401327557986047305407670615798502167886331169081954616768070205423308318746978007751573965463188414306)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3451190793140617581349758247869160575885871266212095226792500054605953,11419201241936317200567167858072631238351798660,766318296183813880995074507363545715669786580233896408,28272586392503978321596117792227215145943654355332523191319313857758740958,9345986356484950338624412213455566692232206828596508408013378528626670382895331406308462664827363,69999533308868935956097005623844453442559667959660200475290491899625709528248030500309728304020472305,512272680335559623499224265499331201078589329347622775738464069414765453908011281979475995369292720393157700639015423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 32693740639054442502161369290057146622624089811043492099274846854530968556663311881638897052442088181971239764009847332939510535571825189107097371195063989833460168792500034496098254349586385506007613268676034002776152135580668546328107888604689167518865977758210505085736523882753933256656249625194287342275086777333617819660602081584725860253360642775021465614070634120156987853182869457417261425235427733057800573730726778567542732028147832789469082679324469616867169324285838235253358829901876496220961894925321522217361782184105872290080652053459842959110941661777255394267187131327307127246599288427798474299078917457332729504982671254203278931604835967195170741239978423981873192074050813845278793600267610979429587416824869606676240646019353553535016606286478923288893911708204917091646662181618675021461334682861947045557998818799829063656957780548358064314321760514381012339443053907015773359146215312644427505034015918562225503107792764747415044984119512418467748931955402386055468594041265920317781514456362311366603882782688976237559447317083490156546148006326981834805610488586060182945455370885170977156980778887238402713789027250442173600460255999139828793721345798495665530061895210032246974727792640714083720458231007267345919355808143725717318128209666370928164483886998876687430502897444493131717260560035758998760216413607197599242318350514837061469945746856362488471287446537580744175099853728263174690075651028858171870789588408216718597906870683319924966411646179796967939424189688151641929778677457771665097756634339092066888206274790047354790112292768862969714282040457785772117048182917142229607894210157838941353914647987171270237427310582131332364721083005757231311575065254583174047200639987910433724587681975141564088569653317898934947413328455098263355026371456791716601809053749540290374377260640842121164619023588117074790112069260343552813293646830256268876754531594488588914476751664214755897812141397903846553878194140506302052330611779930305703683705861150337042932881001646042740082062757776741025119968883874886612405390061363411420034873832234703601588195126645636427810407958235612256704996947879303215505573432122838834913467417447186098574241440892721086120889763369314396280981486880805501839109381149852818961609687280651880708751267876922275831558397459764769752781627543853468911754045570432035104026544362168695962644369026538003990037815931638737891443464645227715895688353752949456050775818688899042143789688432818669948946361253047026998728225483787545091558955358153031051963468474256234729627247058854987231147676410160775189847609332500071032314185377537171844775928614689986070476832628466094734980750639884498430544409939641207081427364005137773628989868964666448688428151667396396058928)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1393924860501672594173350275675212614091601]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 338 s25 16896 (Replay.Compact.unpack 338 16896 45063791778521206726660028020236008957129518173817212891619971660637900999689407480945354325195457736308737639474438918594570042094718510814509427152590103634637822313817798782311377509042332817828131761003663615154008845688057918824187744500853003528283566789222889992850929407486048341785758227171170071111674358319160144020209667989292948043563030168077310797502371975603644518495988401918408934333945197941919775394297230692224729560088378155061042009118874225504697813671757982394076257426777754012899308176174026387311810597695629601877831054883083687308050821037301412990163705048888330117572876771596520019620278983807000929784995192039493285993509174125514401912202286508839058445328490019599910701061909211853064954727066138574129872889695587161452599704401097041279003496873906273828083219511386789873887818945123331161867051759705876182247527267967363706409703610970392444207092934825163889785584818441552535317135344335582083116320860017937109878050980932553707833809791179488274213486024374232353942459812178869955786040609828786358812484788358862511957783872317270789907086983650841356792305993856509752815324245211334600398441247646517316949837384701721961390696606350572508728917889913304393120135848510069942908475169738502344811332872231863712765527569285890302924850024270123273531563638709575390920633782562208089332216769968695411877870148122148121462938848598623467035349538607615869254471011541353108024873171449547881797804985656869068828461228431281666849436687083213900866724217759627467958905815670818929077282506607351396200995892352569761187780389992050202471224577229510004407099572450192506276191670702314987566474640503441682991939043832913431519567838224147947118474352571332676365168566090834323497204929096036226278747214933143778736371774233160276481990785698283690352113796158463564)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436230931420252541730299481737856480468091360188286732599296 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17233
  rw [show get s26 17233 = 115792089237316195436230931420252541730299481737856480468091360188286732599296 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have bit8 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436230931420252541730299481737856480468091360188286732599296 : Nat).testBit i → i=44 ∨ i=53 ∨ i=125 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436230931420252541730299481737856480468091360188286732599296 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436230931420252541730299481737856480468091360188286732599296 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436230931420252541730299481737856480468091360188286732599296 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=125 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
