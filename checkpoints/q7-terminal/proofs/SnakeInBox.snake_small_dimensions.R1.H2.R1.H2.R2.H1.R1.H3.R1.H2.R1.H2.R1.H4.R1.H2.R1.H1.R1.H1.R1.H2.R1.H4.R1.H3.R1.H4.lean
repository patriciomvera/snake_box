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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869319544422404) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657363)) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))) (.fork (.fork (leaf 119307280490633) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (leaf 120409073885339)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 121506572181645) (leaf 121508719730837)))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 122608365592719))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528744465))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 123705863954589)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 88521223381137))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 21442960056323))) (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528894275619) (leaf 55528894275589)) (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 125905692565667)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 101716705222821) (leaf 97318121808009)) (.fork (leaf 128105521160357) (.fork (leaf 128105521225897) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 90067113590792198824411146) (leaf 90068884532266470469812234)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318390292645) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 95119232770189))) (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 103915460010125) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 131404458762415) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 62125695688721) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751783081) (.fork (leaf 132503030849705) (leaf 106114751783057)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905)))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225610002467) (leaf 63225610002451)))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772813337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136281)) (.fork (leaf 66524279119897) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (.fork (leaf 103916399648923) (leaf 103916399583387)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (leaf 103916399599773)))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557073053)) (.fork (leaf 139101174472861) (leaf 139100905906333))) (.fork (.fork (leaf 1564735) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 106115691389089)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772278987) (leaf 15772377291)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))) (.fork (.fork (leaf 51132458688581) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 1695823) (leaf 44535523139655)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (.fork (leaf 62128917192721) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076883)) (.fork (leaf 51132995625029) (.fork (leaf 46734814781461) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530389) (leaf 121510599237781)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 48934106488855)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 123709890978005)) (.fork (leaf 123709890977949) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123709622460577))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435217571)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 59930430972003)) (.fork (leaf 55531981545509) (leaf 59930430971941))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 1925227))) (.fork (.fork (leaf 58830516477995) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283)))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 70926889361469)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140203773386943) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3326235)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3326247) (leaf 3309867)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3522869)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3162443)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3408215)))) (.fork (.fork (.fork (leaf 3490135) (leaf 3178841)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457383)) (.fork (leaf 3178857) (leaf 3309929)))) (.fork (.fork (.fork (leaf 3359083) (leaf 3441003)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3391859)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424627) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))))) (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 10603847710)))) (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 139649520484396)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 139650191573046)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.upC 49 0 [48, 51, 53] (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)),(m.upC 61 0 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 2 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,81366276542481,81367350284306,81369497767955,151742536912916,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,433245435105307,362878838411292,433247582588957,50583172648992,59379802542113,332092513292322,340888606314531,340889143185444,393666775060517,464035519238182,85771840229415,94568470122536,376077273894953,499222576205866,376077810765867,393671070552108,499224186818605,19596021806,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,230917039886397,160547220000830,230921334984767,230917037920320,459649822396481,442056560644162,477244156055619,459649820430404,512430675628101,477242006474822,512426378563655,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,63089119310,63089512527,63086891088,34536232497912903700562,204530908565587,204529834561620,459650896138325,486040249208918,521224621297751,459650894303320,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,32174977212080062009455,195736426352752,208931102888049,195736424386674,208930563919987,477245766996084,490440443531381,477245765030006,490439906529399,490439904563320,208932176760953,490441517404282,486042933760123,486042931925116,490440980271229,490440978436222,34536448719079703908479,230925091967104,244119231500417,512434434576514,525629111111811,512434432610436,525628574109829,508035312357510,543222907768967,525628572143752,235322064867465,525630184984714,521231601340555,552018464051340,521231599505549,525629647851662,552019000922255,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,22281818272,3664450022650534889795930886305,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274910391472306,266113224183987,266113223659700,266113222611125,274909317206198,274909316681911,274909315633336,257312835670201,257312834621626,257308539654331,556419732115644,547622564827325,547622564303038,556418657849535,556418657325248,538822176313537,279308438048962,266113761120451,266113760596164,266113759547589,279307900653766,279307900129479,279307899080904,261711418069193,261707123101898,560817778692299,547623101763788,547623101239501,560817241297102,560817240772815,279309511921872,274910928015569,274910927491282,279308974526675,279308974002388,560818852565205,556420268134614,556420267086039,560818315170008,560818314645721,560818313597146,552017925607643,552013630640348,4107749085576597726,2317670402008590994683928187105,3723878398533908715133967536355,290175846307156131593326821,33945864616760112255208,33946116849130403926251,35421892403824187412718,374793864665728548109258994,2525699939344351588941450088692,2476109802223759500190707257589,3367337155829698736959615799542,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,6174249214,10469216511,36780085505,38390698243,40538181893,44833149191,4026896649,7248122123,11543089421,37853958415,38390829329,41612054803,45907022101,120960507810070,116561923903767,116561923379480,120959970414873,120959969890586,411265404080411,411265403556124,391704363136410020340699421,391706724319651455163306270,31289353326164871090463,33650536567599693697312,394124871286943072905269537,33945864629959086248226,191337842970915,200133935993124,186939257491749,472847183614246,481643276636455,468448598135080,481643813507369,481642737668394,235322603573548,508035851194670,516831944216879,503637265715504,516831405248817,2525699939344351588937154597171,37635807919851809476919,2079965361398734984301899256121,111947714874,110876397883,20203726429766389912307142815322433,27599554015103870439747,473913975381508598435877188,494455678061052546466844998,2535534551182010454857556201799,295012731600610359648588105,113021456714,1911609144309427916660282003788,102822875469,696982703006230876627884922821027457634641,1911609144309409902263651832147,1911606725867492890238977347925,1911606725867474862646328332630,2337464144601039569515252420951,2476164204180808097877741506906,2416744296976998214624686018908,3793203039553154290014651683165,696978715322273208257674721511243397075295,36750364204313750999393,302267613945190947773813090,2198811229291259196762999066980,102823137638,116242747752,102286266729,113023684970,110874038635,101210362220,30550979072081988686191,30551231273664879989107,113021522292,1862087914042038434918423728502,478750269027835068952154487,3723878398533872666537954611576,267197991683150166724317562,102285480316,3819501137640591742,3070237586602510439716137668991,2535602256784031652815299187075,2535592580064181918814509732228,101211738502,2535609512110016986025940717962,2535602251470738818255721337227,113022505356,2535609513438380717716632736141,37783417958417406103951,3783299521305122794240196153744,2466236504464184582819367489942,470287788290532664729211288,105505984922,20771653705709708188292620749050269,32616671994013257273758,67797605706495997883648211980384342434,3070244840157428127491185906083,233348806820012627285971365,37783417958408813056422,28484961770008722477480,309522645683402684265075113,20771653687573164220604610439745963,105505788333,3723877189608053071708579172783,170161387157184808187556202357419348407,102823268792,461828407236833154376339897,3763492480381354750471275680186,111948763579,94768894396,301056475002715806500065726,309522645665370692764242369,10304702166201142054406405964435909,37783526058004213338567,3773395998924588214412358717898,111950074315,102284038604,3783299521305122734857978089933,2535602259293131203978389131726,2535534548968130914852006564303,4169529558678970041954773570001,3793195786736214438385439805906,83493556691,114095002068,102820975062,696982703330798930958198791397331092312536,284125610047548079492993498,3723878399419406515654096589275,2535609513438380752900200042973,1822452069906183584195434549726,207959003208440487017452000,3763492480381408740881655828961,3733781915305984538622387294690,2535609513438380717717438042595,555392668548685884668290331002590109766117,75729922594317519256485578309858745209281148339661022053995001,2535582908657625010577205105147,195869154644657168963539453,23203690671332491853376231406244351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3019371627280231163299745789021115028275453388230171159164823221753769520643445454067917316708084335189967045518795379115196088436284400569342685093892402135319917509733875927459025740822236503298181462030617454008678179361922861765053184126867216204436200529766856041140305150095702639787587955685035328489103592406357279724441344872837032799398097716669147171940651470717537630998353696097621109521763353693896941485909367019543114023022601266804564876527815725402683468899342752093960735866180548933830216928359816958414931885392910473828713676713197399710032725318991294055986063811451741891049697536832831817371088539544977663568055151414723254548375435131892159818210181354418249731789774298675921635635605525122232747390600537797518019933903191173193927938141538030371989594936488663903366349098063156563308393367839388839251056508391972723800548279085678026317247792537038857870647858242968662630862215926668140247803068668939951249557383472388631062971622451181534104992587510844397649352030273673370654712390426839186949195165203088672803429772165676705558146817664385904652008234706274457269715766689629148715981671454969106429297762636154352370301561007552061531629222480754273579789916734756431979683799121945893556712661787546734081241860044895470073526561539907656455078724830183865998679061707462406412546868461253315839834613884047422675588338454862082986039218331089022895862364386136810279042861446337455455297829331554914055846327940324869777962531705377009113435041988185543177947636943190576706955291675671952162725923153336109741106146232391095096463049653253386707931557127875449054744597173135145740642973608993884669150971949587888592171329582316205571002825637858660805764077908097746440347660512122137716801497829521590333733756153946378850319133752132304050062021661000880332897845081426210844704968121083141142439144774745588190466501387785301125354875298154757758858323594997812598315939797038714671955435059687037423625363935521383202388702220778322033714973293666558414930562166123600220715726350111014623765795580164044174108179278841749963625003849583793847684641726335940975152784773159466990267671241100413341713560509832883016238733370351081023042540738744878645565604046212655587078349149713208351381923954003449008483887551444993752964777351789261580995710504283184419593640645746050332054896628492876909147011856008573711610703814012012245191711021745394694723596847692932335794032938049837227809905414163304520930586727817438600447913381305110967238208260188959512154443957120290175155729305303266204418763993155960872790459812555861156943002832256146018701184781102426257598484568453639332868008883255571971632907292042833103793713424684658986512300524165577191050438468634930558218549940575568177581431008046050958378977561840766482208197796349757816544110526003823172097862052317827454953139283211837312588991938878631635392169826348658397990113537347194997767560413063730921381600717618058031227196443464197708218615521512544122699887924881551652107466227978490954445712624799810542758256509939967714252032655132564907585809472642873490665471828641677847788704814632762965969388746774407732163171464317385786904094465963655288191579864240078486117947497777249874727464498090150129091921737796546774950279980342755413453945693548488823053061378007271343675149791625994770278719756639065103967947170507270593172155619767637780315352493432718367949767166616291950859161493413371550287765743038917230841920085361082066051107651561507914707020578674805295720144989336572093282019534625431828789713661065422502395440152250813553262277383968881220890390271762180616979905987048234463704079017279610414835718040323515097358408636408481081866026078296725442760113398029456315491803269847940852778548688006131033158422239608525653202492456689304040755759139088489183930715376600049114322541251352262875386790819982678181870550639010006541221709054804297585239017260071804375659153526303792565236452052255914402983892869352367569858794199062572354266720992686757538756862709487786654825136492102566976682415070274566293622573907039290560280302741400309228906919232430935089407283672455427109520285654190233014264208985908268112465837114349150592779643219297533700847257284343664230078947945327750307049864517478411492128074847983352636458563452965481104900084078350751292719106)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101212262912,3070237586602492414317411734019,3793203039553154298817187156484,3723878398533908730519077163535,2357267558304590876233798455826,301058836456188620449813012,24989077542822864908519858592584213,70456386216624323759461067773664432665,372358007887384040822149659,2535602259293131199580342620700,115170382365,461828554846790351815905823,30992789678531565930422283925426722,3783298311641415349487571767843,30992789678531565876414272769593892,30992789678531565930457468298039845,30506011840789780536677421177147943,479958604479581744309408305,70457359891139638563532955323616924212,110873776693,115168023094,116242682430,85080734143412216007620653001469497928,3080135061992547499192057729609,23204007592447390939370031166296701,2832560357779561272978568680067,28558900509164714169720504127623813,24502240263406274219370601326875282,3783299521304960605267365434004,114097164949,233350430241601706659713686,1911609144309409902262846526103,195868859424670205243167415,3723877189608053071699988222648,101209379513,1911609144309427916661356008153,261155133526676654000935644,276870283918123871910335207,3723878398533908688737902826278,29856974740725743914825768682165035,309522350517419321306485560,2535602251470738844645879747385,3070244839271966393151471260476,2535602251470738844641315820390,3763492480676610742045980365695,3080101211478870072072065389442,25232189124438297957444504305406851,3783299521305122734856098255757,28558900509164714133691705498047375,3783299521305122776637540635538,3783299521305122741453168022437,115169989542,4248750463800889492696113746855,3773381488715303467134850044840,5709671416650001142840271284790201343992959955,28558900509164714133691707108660180,3733773447659456241663342318549,5174208487369903609687018976162391751464752094,1393934165665600077506130428635411926881249,249905248999747463862172501622948336612,30506011840789780536677421714019302,3367345621852282965716307153895,302259497341767517109326825,3783299521305122770042350048234,2416735833167861145130045182955,2466271570988042082564615312364,22717170333585490824875045145940973,162184964378319173067663356096038966254,374776154674522877107835888,127895220370994013727906730510039206600894300591091,2079965361398698948907810526196,2476177510334501825987165656053,3723878398533818651929728488440,114094019577,113020539898,302259202175810550217937916,241814238730091270764696573,109799773182,4549820300882864046527025410208304708802712575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 905760316661666464446326432292560988705639134952085088579691353517778948371336382945309664313339072140059434739572747733114682705009731139931415543842578502814190030323696431618620800634705550064669687863649807024790265931781372841763834397074292486058164237969064416393458099864653033167904673161331826359381365010613985244970921894773445821762168550303528646968936370409431479119572179663626190789717688732056010743078337200329639085220101086890796951716276479975555972855215773334575361200914479308342046666604484593445372322600642249982346679352989443332298185336219120806142435160071302959953891771943923781966264314014985015561930006082230465802896427055499822476164671123926414557125888035007419965373166387619692087072831642366223682259262450254050311048913324671552049804435213469643549245198467682109686905759955667938920127856970219967333673388338640783144463305212960535637761692733490179421122259811992947902044043682447750564681031373022491514336919464417121467938183740335108895411859663073193545659616862776419469560022450892287554123535549756653704422469176465839160851968897141533586592065867524662404083581061060643954917104441966073545042270339602003396076771909153009739017776683324742609803740998423728246855569116783842666287044986806014536055436188562585544798854216203726375237731242984599499488785020014454782847305695357400870224616309068058844677800171510518464295706290584426380191330643731092574178556772075103530902440142181970611006211553787175947484102806529397097422770736257580755798205005823755220555226045894558301331052126374043058776041314571088206337637447914834230882057751840509532812346014232848580227834157244756494405379404588974167669666166397530124057138791425590336777877954451896346432472548782497270336105215448739640261232970449497237383217234764168297518752612579723299338357652094807001449536573586769993900871564068596863172310306466866627438200863880503303913966213739583197329114805313924037637090362251899111365303081305640135340919245086664924551918884655849280896638007728851788649645511001670781918933229882675624815810566184359167146374776389361291379862632176469853088600820351362909783493959167817200052973930185764607544474980320478657099740244400300301607385445707617190005989958798927040218329215373980591500192494888222893634380102119782767592916024233340374659121737167664407415275955451361364976627571618263417892350076282881295260895852935520625738312806702607246208020045838230975534973513734685298292553153368451025410663989911935267563356904843105912134078379053077516346622096563728332180421829370566963335567918586815690835339783823261074949942644277762055764090512502710824730194199174817653987541858851220296056789755684353130505024009311375646636698235406187846554130790482492408695885107821372133569685160670067730660881312284796725364648548875250264112880990420185724275768372016912156159440203221850143666889087504543673345495864816629850261856941361076938131835847333416020733707565205734070533680445144898926842778484727501503059867229960792237356352680709060788287610569122815545671738103915696541578529236664627936879369720747752090662866653900478147555701998218236279081604116025454949066442923700313946010600866734)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [461828554846790343225611264,309522645737434884140307457,116241765378,29856974740725743914863152077509635,4159633293247878345022501786628,85080896313544063617944993504364598279,67797605706496000835523644320311874571,305895129976429694563030030,34831632655246777521168,2387028895017181412211581785105,111949288468,2416744296976998214634350711829,454574557099129818909021208,84413117695186279659306161701256827932,301057360662648111433389085,10385851611652834860714722671236132,23204334447303388507430738125689893,489630011036498777707058215,3723878399124258614864468775978,3783299521305122770042350179371,32470161148251430589485,454574999821002989960434737,275660471844029208750068786,275668146031837441188992052,3783299521304906568672933286965,3793203040733890052314860622902,2179007819572186580172700783671,116241962040,23909826915584906826810,4576057476125529150,127895220419994674564521869248765150071068923040831,30507002266568192810809319411684417,33649779844097590301763,35420667275173707650117,36601258895891119215687,26861378024972473799753,20284846164662158320711406885868620,23909718829193849738318,2476109802223759500190170059855,34684040540910610682961,33059484033738884518995,20122527447360128641001240997893207,288967363785980987213878361,2476113429001218344082526770266,3793203041324257920268679124059,23909772878986988360796,32321614270791040504926,34240472037204135482464,102822351970,3793203037191682791817545258083,270826244341085788651361380,3773395996563116707419159270503,37486702611429177889897,436437274973455094019986538,470287197922664710911759468,459410703171527897864082542,304684728561435151883965551,253900722036519262069841353059519665266,33060384698677232178292,30507259758095331026126583596061813,1911606726310358863196350616695,304684728561435138729612408,374785156793719442012574842,6277847115115664653300059952582725157459502967678234399867,6277862078334847772246122687904877602660461272206295831677,6277862078700446189030833723687214168022258510735338771582,6277862084547166471115746995892175700671184000103981913215,6277820169044021992850682690402278230831376769904113226880,6277862084181568032528373272420398769386629152563193582721,6277820180006622480879902536368875128119889577665321374850,766338759927525437819781166230660825107222701391877251,766340952179981434174158471757909899531752185290691716,766331816322898932927898571386348016768087476317590661,6277820174524876162076278207650184384929584771739074040966,6277772283674250161570828253508755514231733611710855386247,6277862078700446210822862587410381253214197214897155478664,6277772278558369933823858992057679783669388684306544989321,51428123564033273360352405108170685120268801982904351254254730,51428123608937181843806093625708472628313501561968303543817355,766335836299906133705277601113811076819093983438705806,6277847115115664762194405457047340558177307980468239864976,3763492480381408751883483223186,33945288098829181195411,34535439789602838221972,31584104822205959607445,31584104809011551474838,29517529023204852634775,30108185121534821667992,31584104822205691008153,309522350517419322648663194,36750112020318482076827,360275538129065881879254172,360268454363168795297649821,340930363831955191593768094,336094070185633119124133023,319167042423477278177629344,355439244338615427194229921,51428123617915551242121278213065916051402640537895621602186403,285340291935918021595534500,308303831273901293110203557,233350725623694065024930982,308303831273901288814711975,253902021312832249476519080,282918750245189330402219177,454574999821002981101966506,253902021276796855387788459,374785746963422407639733420,1257898213499503969488221246637,3723878398533908715125376586926,3723878398533872686328894493871,35049271596843900279592537636476080,67796956609947007405797159546214552753,696981374102595161235098419262847787504818,493256788495342665231176883,493257378863210619048629428,4120007117861997082942353642677,4159626037183951283645597422774,4090301394983969988251246466232,4209138803052015969734732485818,115167761595,115168220348,4248735956100614165207198209214,4248752881947676631531862561984,4129915477421837873158001595586,113023030467,475112864947218479671547077,475123491568991181428036807,489619974782594029768021194,109799380171,109799249100,109798790349,109799904462,766333278002964003490544700265128135585472026162631887,766333278002964003490544700265128135441356838086776016,766333278002964003490544700265128135189155258954028241,766333278002964003490544700265129021065216361240073426,766333278002964003490544700265128135044881738786772179,766333278002964003490544700265128135333270447029884116,766333278002964003490544700265128135369299244048848085,766333278002964003490544700267547758148161157647963350,766333278002964003490544700265128135225184055972992215,766333278002964003490544700265128135044883940227028184,6277802213400281116594542184571930895937154358132765299929,6277802217054659690681043005378581430315242282378776155355,6277802213400637988411403342391670919905262917716500944092,6277862082353977220460927005614856738342169988233726137565,6277802215593158053350140087174896597598959253926750590175,6277820178179031668812456269563333097075412370350042125536,6277844123421857698325868118735632320656406430741012288737,766333278002964003490544700268756683967775786822669538,6277802213400281116594542184571929686273464980555208332515,30255578934535570724068,34682797512225863111909,93544713895070235278863742216074062604675294041320,93544713895070234873106610208739259663244177315051,93544713895070235278863741005229781606380325967086,3723869934872273547237672064240,295011403236843491831715057,6277679482703178689777269275428130167503140423287308686581,291385954105665107338073334,766331816322898932927898571386349492921944538799805690,3723878398533530386369204688123,3070237586602510439716138194172,6277736354847366016876105066629406753077102107471310623998,302264220284781501363098879,302264663006639271734514945,34240472021809630516485,766333277378483244247019402827884474024814905667228934,34240327906621554660616,3451258262443348090552245006514300515969594049331979370428535660877065,37192960029468036306187,249913038346299138246847887147439756558,167502525477800362327216208234809529617,421296175056100065825070868360578912112213880522730545823320773907,2347406355559875410397355840788,3733780701214391954837116491029,2179007819572222628763344966934,696978715322273227600782983254887592301851,30507259808878185001849201125791006,2476164203885642158507327034655,162184639830051325739460439622682809635,222468326869541567297983781,766318296228415366075223820063244547933978635921659174,2476109802223759500195002422567,3723878398533314149815147074856,2773168248785530329362929947945,3733781919438559667073521161515,2416744296976998106865030305068,264782796933714012697236782,2238410805652363463629657445679,2179001772729533281170834887984,6277847115116021595895653429957666791325645229885501084978,411048357058066173695497524,2535573240645593299669373326646,2535534551182082530044854179127,309522645611320888891643198,277153449070441320806481346283101099330,85080409565402373451361176314947867982,2535573237251068093545686406479,2535573237251068093547833759056,2535592580064181894622837904721,2179022327420179975438831588691,2228539928991595186434796557652,28485214011174031922518,85080896402689045958799755536240186712,766318296228415366739837778341620784693985186845955417,6277862082354111073932779025968844691377749348577384469853,28484961778804815500639,291384330143556117121471842,2535534551182082505855598105955,2535592584786602458074896569700,3842681951956134581177951196517,18499736594158879659962358762181990,309518217960342649125508455,307092543226093552830649704,272041074776388188205127020,29856974723800044570495395517994349,2387020430027524740010880669039,299846662153940440689710448,392916535835196397548017009,36601709328421623698803,766334374842908404824515788819957695415705777256928629,37783490024808610927991,2337458098201018016701543388536,27599608148458812937594,19148892559436573398894741836928379,4040787420632753455921579234685,6277802214130541286195194945398361430718994229562262820223,309518217924197287228904833,287759176754980183470413187,51427657673417325155595807522433625791656077736555651249083780,51427657673417325735453298297414736886585088712080032622056837,295011108088942715088803208,275661947511497510402856329,45677323562231731524274072920384882694458347558282,696982703249649489134464017534816590239115,37045314008291889780109,2238421686427551918456736683406,499305107644886658792232335,5397357526731373475494443725714463767805498768,295012731672674566862411153,29856974723800044570495395249558933,19554580314809042693171859540841880,2416724951802412882353000191387,295010370201160965587342748,3763604910925408868345193043357,85080409585200949090504828480282989990,309522645467177112707241383,307094757591989314265683369,421292960738577996979439761597580517467248642374294181457180366250,36455018197933184128428,51427927407601217946085968112631516819491738786248495675610541,34831632655242214118831,35126023839124121130418,32764840562511371802036,2179001774795568621825156584886,24989077512599129068293971209983415,20447154954256206821151155791467962,295010370201167567220512189,34978918342278345528767,14280529874316782128285604215363009,13955308070362652726132898336478658,3783299521305176813237878625731,308303683537812519241291204,28042438110221288936902,2535609511666448367955760551371,227305653569578170133059020,227305653569584767202825677,51427755753132671011058304697649174975473873310054861749229007,6277811196886094801187613510559266774302587641820773488080,3451292826677520933013224160323722747179751060019609535076214840366547,168822178809387606603971444087015478741,2535609511666448367960056042966,14929656121781454110424799922886105,31879811277092125316571,6277772283674071641270376633323993621722259136721695675868,2476152119645536931389383808477,295009779833293012843763166,766329623847419151034602829397495517816061637579642336,85080734143412216745436372754323117537,5665069925587676673362733793092482113867027959,209169109619915558012524024,3783299521305176784648696468985,33101942368427631102561061720888826,285334978570979689565918716,220050179325580277158221309,270825064307981805053515263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9215121183309684561235454697379830687904972013474088833274334422087367480069755912968188855902365566360603363076233909187331921414943666574752458647335180566123491153046750556029893926657991155296733447319306143144969543988325899590198356688292383199046272699322460687476805547061996004109244622168493610699978288275362196834913877748745771424272241323647175735618755413780321362588403105628264561514362687381559896410440285138823019705009860309173515426964601556141488111690575544325265429807448520645131962658354343499177308006236980753627977778505418831295620222530002898260548249372072231618790487938694042455927200625133539899851062452240229578834925583367427662533010970937668321491139548761157954509442612517396486093659612043798181312255696252579859677720780361039317968789086640418144228872639735885213846500109384334693025136692998746407423815051487035810274238894437125193639681992966178869806607614838462581278332656226740366281010362091978673970465128487569323034621889962798883126394043511503763667789531090766783837873894375482339529342730492340537650186918542160065344072248727544954523390050216614107446036203903663295999313813334650936943107166650903498927959649831274999638871364027334865159531437510416389263162239670334993261521408364644796160930715466638353181540455700614229577173265106043181434570340826834982078988074388820261903886741595016309643767156347055441260132547650364626909123016230458312391636082581069083156424310332355741391417716854811806568123192819425242867417833433005968569999561003087199770525747585534400733552545446224385867330529557941973162341988345971108801177917862688757757957654228147767465702935182294225116380729283553121690742642804538615312546999785298416007268585758409743170857200501505581968206654564188020451125928933082620879653613998008948176642337193030868421567583331947638854365957030194918981912916599337095764571311102875487040082088503545854085908615556217990164049289560011789420060848658353771423335229547461736853641722057212226245997390083129984676625423192101453424504859971791184451896569514408614240220505283025790602754541088324669086953329230738232989153027830667865661973723186532641597483958535070073902810360583063962007370230467811414743390878595389412638036686589329820978649994674960787024869183726817811790779510230898498117139853743306017285450617030967012848215833118892895128056152138062190428252809637420591309608921108012234861567669701764450385039017707177831323985055915177681465414379312030430478671150926705437176470922957642446219541914125610162278139016335186360505572604892858342927944934455063699538149446617213884415117329587329734117573984988643535434259411120091251714431513720499372476581871756189444614166508049621009092449451063285251029254455869041974884864496734149333123432931375075948685897064696993023433172995375089482779373545380406028579151819486118510203144699779246785489158268982471875740388654692531313753575466573096937302983398369498883145216296799335686148316270754195100593224367873925110559735496334933624529898353162245962284518492385864319254730370999624294714156837494043006639846141434364001365190398781843061658964877061485609004716577681800056859117899268725271402769532466327726131925722114417772553938781860534880330028920226775784102732084179938024445534386412327975899600889903164790865087227945962012339629624078951418844526576441557292747960902557968761298256417835040182038857917195442728155122261911659576592454188897915356963014789228672218234584203320323897974770371817321233984263957508291790498889206040666572592464447620764123098768440672577386861564845446826310914396624565727025865392084422904807381598493184442068535036402740133337767480103769603630785106339389638200863033465726763944042285234726786469539509894706573683184811827660982839571209712743079743626901849544458939956393656855456188330070872719918248198582690698808275688983639655840772328692301140927001404189777919729597991360646105577093013822727969258560274505032188964306388875368492560197929576130586594660266)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451284594534346019175225405653282163285851934960821815550796042212864,51427829339860685622169966101488069241284135959692540730807814,6277865076971099660530369124368145543537291016879142737415,696978714916545807370400975241938217768457,227301668748550692085339661,421300192474776490688953665193033129227199064888740215146059011598,421300192769030600311836789972526980433896228572023513185514821136,285340734711810198651147793,2268172147088005049414071227925,2535573237251068091348810634775,2218654543006877775699351737881,30992789678531565876414268742538778,2357324384901914691888170341916,2535573237251068091346663151133,272038565550731833475995166,290175846667452898950387231,2535573237250959980765545141793,2535573237251068067156602033699,233349544545658172999472676,2535534550296422617535426106918,9367738265731277411833979673708073549715410738048250156584,2535534549115776944826393335337,301058541308287839143499307,6277862078700446227156416199615427499456178371622029628973,34093618750726335108658,51427927434541808556203906054230451238576017897553290721629749,309522645232919560387008057,10304702164990592849198520632841791,2228556853214911784722152953408,2535573237251068093545686472257,51428123608940468795209726350085758053933851257117276519142980,102820189765,4143813095423579718,461828407020607583086941767,273244834714925284021343816,6277772283674250145237274641303709267989752454985981236809,4050661917871631396599383660107,3050424501049698372587767830092,18243686561005654557808087485114705637470836305,84415795567535305761764876140239885908,20040902584573217726409714872489561,3070244848864273304883368334938,2535592580064145890017490769499,6277790243337075786542078163043908460559288341461206439516,6277847119135507894145259332783018406545804750998537115230,261155133526676654541411936,2535602251470738844645611312739,51427633132527814283523708940406720723940547926916011178464873,6277862084547166471091155791142790951480155288400175699562,28272977344649581434152303471211252564635369038495907760362819482421696109,51428270734498338232903632215046978166760659257013988127807091,27599482034482358163060,2416716488878863553430177355382,696982703330798934589699265315005591983735,32617663014660034664056,374785156793719442013099642,6277847120962206420508436360352861345563178606978108102271,67798741600669224645452894423341995649,6277802215958667207260372332615191567611919686821850584707,93547300874077380442434297910889075300852961777285,51427020059480757174962756915642841808509385745823871781967494,51426750325299422413816673858490449554065766880965219541456520,27599554059083795338890,2188940345103552745353074448012,696978714916545803743622939935099366971022,421296576079449385414702018447768485810276247467461813284451522193,10142413177601617588666006243120789,766338759882994726155039475147989770480271786167899802,231611788816937753890343795236589465827231414679486543169743103127472655701662,309521760167585557207357087,6277847121327403423879574007306687368995242301076364727970,28484673513235432609443,6277820180006622497213456148573921374361870734390195525284,4288337944261762636880856684197,309513494747086293048268454,301058836456188616423282343,295010812923025336249751208,309522645683402684265076484,3050435381382074908655903446851,308309291618259886177228631,10385851615279612319558610195355544,93544713895070235035474825763032905882311675221918,508976512940646246032119711,6277679482703178662550027218099806771511308104991931504545,10304702164991035805212681543063464,44214974365898902536844484252674918008472383723434,74445287386268799915788224592718534571,2416735833167915194939288623020,2535609513438380717724418381741,3050387024349290319090063022000,7601558050696443016214319091137970288889610540590601213878,10304612959555172107361790160672695,6277847120962875442864392279047107417111358057823287515066,6277847120229849915519589629981058491196088391081542424511,766338759793682851015412517966446179584665550138513344,2466271568626570575564973414337,302264220284781517201020866,6277859090295240887387545577120416190078573047612473481156,766318296228415370727765263550336123123686108269254597,51428123614927877055225464687425376757617545659537971037476808,766338759303180795511114008483476509385133295303792586,6277847108904015085701340182739366189796028353802449328078,766338759927705106909515421739369486899946675007526863,51428123584990841464268218899199244098304790232952196625209299,309522350373304133230172116,302267762492004611255801813,2387033729982914386746694342617,2179000564689157382078107883483,2377054044537694143155753457628,6277862084181568048861926884625445015628610309288067733469,85080896432393562272676988942349211617,766329257758353300860579213079668703655993587736647650,170161387176995477069626962895728023526,3070166259093691409269766526951,30830500685096632955841576960923624,36159095574643086366700,295010370201167567222085613,36601619197035313534962,51427363338481545535579455107142706561770909270315136420550644,51428123608937181308588208860973517231456263018407627400288247,309521760131528181208061944,284125314881608709078587385,421293362203354880757845988579124684493423096570269758522024925179,3723878398533872664338930374653,309522350427347330101254143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14062117730575740534644529431340649458724264977185013078615062925668762117551655034192411006657046221050537169608125934107940851030496661157600651279468984374743978747166606366102845743518432045753056894946637094310953239849391675300522964157575417537851398078944621118885477479301175165590066306502438905022714197123564459582535969761004400125376520908231960805909331096424547892386895640658947443277671237066781979173716417555135916108007203802762126593001149023223867332104480124597297761813596771598499986651863973621571528830269518005763030578517102753072027428624077451662791242832292532188327908461964934212450481207680469125735857464610945615783194325620654877816632045827542849534696941053932030548600741656227629052665059872456607505033282651472055493635945252052568152694561199363131320300093144314310317954558264968700373571879271571500465947413337135806337788628651015436583006891141019529088216635407685063293670298519889392098196313330239878128521246500829403696601979502280212151633157339452522089167742454635063738344430556402682233107010406179265364763705342512013638729091371823631047271604552046682633183720222238299931107574969573055659909321799824090507801502600548740585547956192797634130573450729199477005122261742699410630641005694688903161253065769079066871976255629901904752521360476792560288527904973636255717084394680130237556173130672645566007304831389447618753384166084968448388055647665683926335185728062696758790192919865827238925639997201953652884633009135761892467179654251905523648751594997322594073684788946268332627743425573834594080198179677356574423415321942976826794937245847043684557733440015097690226562888929212227845183846207016113565049500216987774403828548478903032821786112810667482496440878832812195957161859916761635010423066718820070764383916035177411278462632870165956958183979110115461647556013921874902584250339062486262359852883011329834400857807424580278657267188201411122224787712111318356518593990400817044826457774180741677285842423811037734338196375968366827132883655662706892961271680080831419867625328162692830036978782974203454749977667608544110202022659381809254473031053428022532745058895179867097123880531500918995363252312845682610763161013252187451824248130770882642337102361153737186644766650543694570625963347246607302554670827313627753764971479466444654592964981508142222532321720688951816141768167534482503900067949741257205363832166722177314566292611268208920886418213278710735858008517288052112174951012923432511937517095682238345244686712673701750918108636927900124446322801663768945551039705537133346787022505595156076197337451190289862328596760054014594597911555169467275070584656534069149671242289351477960419850274120724939521694357623320971152118286826406798935248799600602482645673114004684127242757481028149875238608070835627577934014091820797495256564321036929346527890161207146450466045911019770425152903730290823507759846407518532601505016356386021785844287987218627809628314799849369506886384340713317511914417862741983702924961556174719425480176392421388010186583750611669343805266120411409334200926327985361232162913550517374093316286421146604913424545555260045164637602508292230319088253225641317768389343039362595269822451411481142573785915086412294304169029743857899325733793367514320246187804190774237286717775616155466)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [67797524626382444011397843746247809025,2139393735511203366364064126978,264782501767774641478080516,2268154009510857614275298367494,51428246187627267203700507101322893737590922607082267439667208,3070196483124643542324197758986,3451269787403786234566638998860797166524384454168738019156456667224081,27585225986602111447124855753578515,307094018911426702230722580,3723878398533602450560311924758,19554471362787401401801764527085592,25070207189704084920671892014929946,226094366260204621716723740,51428270719526714478825851396267347339286548747625776954087454,10385851600772502340019491095222306,766333278315266993073775919511109851858459659685206054,2268149173217337386396398393383,2268149173217337386396398688296,243021246520722781740603434,4159633292952730481638819895339,10304702158946406833337084407158828,421299791304283645894175442339170620229726781987545304078765922642,1911606725867474862646596966740,27585225980556892053241351174396247,2386996253282290156061313079641,1862054061462415769924861598043,37192960029470452226397,6277799224630012708612099629437757526429313613778963011934,307089591747041759301736799,307098446184197139888478560,307088411155421041890171233,2535592580064181925415606458723,29518339688731844581734,35126834603619243170151,37635411574486292732264,766340220983305772386174997207081611514849872261290345,309522645467177113512548714,33208084958790971988333,6277679482703178662550027218010669044053662652053321029998,454574999820961199659194735,309513495017311066246388080,272041074776381591135361393,2535609509748077056287077996914,2535609513289851920638067120499,309522645611327484350404980,6277847115846237066003923329087472389070637416690474162549,233347625940143951204358518,6277847119134615749998454895045763262682274210916322384251,454574999820965605759785340,411053227052551430178740607,2387033729835088219379450681728,51428246187625805122243801036608448747868089858903696477657473,6277775275366986593659880885528603596011305176499647551874,6277679482703178711557999782346472027096890227759122880899,6277865077701449065781582012528127623629974088720967932292,6277787247623024199083861242862733791458783332736731322757,3783298311641415384663353432454,51427755753133768386160706417825060591703816278025602994674055,3723874771756359772857562864008,3050424504739029172934121658761,3763488853161210071018967538058,10304335654941447557899518831368587,33831970449157917228006705197619596,10385792185693475230774514389129613,20608176124192823071773857920719246,10304672454430092956103678298134927,51427412378339218842510493329330633572873960734027767304558992,25070296340730316931745904729921937,85080409565416877166995646704291879314,421300393881533317018215725544403561781290575085074657222994565523,80427462463830570631743914838069909908,9244375313765968602896380110397918853172734368122965006741,2476109802076023411418449385879,276871612173775768615229849,696981374102595161235098419262841076455839,1862087911680566927916634642848,2169128477774349893546155841953,2436534410725430145565474986402,2337514925536680037839022496165,3451291179766721048875208294660391153424133020469566464375116438837671,4090308651047897095822405212584,281713808976379604833343914,461847149182795861154797996,421299187868698787105388977806855875499256836871722446561046043053,3070244840157428127491186432430,307100807313395377035975087,1862074615858022673997233527219,2179039255333403841418693581237,210375526448060995361053111,34536502762275232356792,299846663739398848977836473,3733781915305984529824146790842,2505892903733876423708277283259,299839283726515937513871805,51427755732171083554632377607681986157914925919291428880914881,275663571978020650780596674,2337464144601003531920529037763,309522350085058365258308037,1065605694123323202886403400936096342299163153603369417,31288920899224704031179,51427338818552891770631490205602024361464595924272596125096398,2535602251470702789458702375375,37783489987422799665618,766340220849457728436188603561708183110473532472433108,6277679482703178684332751648082040878307765947582213659094,93547211720097247156556870506741802076791993932249,265992165457110434103040475,36602663981590121454045,3451268139488306865611925598087777236027353039035526326472111075760608,31803828511904716340441233947302369,308308849382854663074552290,309522645611292308568742371,10385792183276066169276841876658662,2387025266911683102404143880679,18199259295180862886298241711057086235334220266,2337458098201018027696659274220,309522645737434879845341677,766340221161749828983678352776857300472563476276320761,11419359170841622986753445096023627449085368831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 15547484238462193556655452208052217294501138660755585394171870216027752315500218555752740791562402224479752328861781551486791783931249569336538098504487526060259723908305422079658940039578831057283465758797562800117301556376729793282240876452582157140802020778059328355405833599014069310905909082023455339363860467353860725964807841257865947285398429733520856518909679488976457061904459523995070882531228579842572695672454677867527534074930127356928170656555981607308418089055133605484134389000329541358045752513030041374046824696313548502338715141452964698327228310869420429918561713643353495370621483261531964603098149653442648313662700196897056298735690975078609910308511485320796906312627119139963877661484574624085893180914019169388502251798383157374887377809018329484547172961065679896549947399623653647831548481135931913383026199413179874809547690273350091850028947682319196741575068360060020816417888831235208032956683038131251997371722294313423713943015083819197511429021148564175008142101527378122311481061372465707363029816319021098237104327689947041547726354008698530724876136740702510507150322765704343372095380161161609747442237685385248118579412484527354588824473652785713544293344607319391855606113700724377141544343098778082269837151386329427408787761568034763863051194642765329938912194131502356125319121154885326467020269722059027576377030956601654819550827423234319494383517202592745646811914692100198278633608750831946124718541401661445990841286087893294323962846209205862002052322812672871768891139895445269679612487895876311592355794044533308510839928039566302725725318398408295528915891625353733996835270200861487024453067236160025918305847058289815561320595557707990181359666346153766128092653488461148685930693748517203689502648558624914289653854972979265168429752091763673124740128293089221895634642683805831654619485783373611976810358156275853142678782622249255309677204589742734544337792528833395605494482459413400554440884403548441938120962203712718790701855923982398767958182813485338933580085122079767568927927853342916089786735132150007032918780075395001663647470755653506861956072450776352381465353394909949221056039195435076472630519430837581827396638455099806665518705171284890118185046234934170250074677187743439230859384126922293020934274826026929081913750375708141147418908074025147776968527068348108753445614947657946557587099230777153500589211529979997955237023663834356357750296715504195551883158538539153117136884559325363510719808332416518405909248357592173056193762964176430976345475083512316840239955358443027724690232286888357387370030499024542895633637842054524216792442721799873556709058307379950116660427003040949622880464188481824609036959516372572196021050334581875322243922123552411151311452584807261525743841886121338437098861433215649515556555632270579221767070761536007101673528696136063269648731272351809457731756604244318405835501450640294790277337090478651358666119312642297473257253390840326463747109371186924589735127400026346764737705563498623505340772024558587414082890658041265099114008796420044490262654760825915726101207997360372074426351032797306861301196348268307766828678569043470500928051853206419985151874652012001140796490196607755347592946291888057046262006931326734191034341430028543339137686740019660253472664949769866)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2218597719509165467968665033230,6277802208284534742319424943484759937942516068584980355611,6277679482703178673443715663223094804102419251370625735274,11419359132954649645644166989834872963584105074,32322569069099636365939,2387033729982662174168150743669,28272923426401551632179843925152150305904315204906068409630942980811922042,249913038346299138246847882733287086715,204721233600970220444824428248038513278,3050483746679000834445918476927,766318296228415365410609822170787939647648412869204608,34481364113432920647118142201961090,290175847388020042164214404,3070244840157428127491991739013,309521760077484977357625990,309521760077484977357625991,2535573237250959974167401634440,6277847120230741977996632083698526887219486475658271791759,227305653569578170133158544,473913974660849086315436689,1822452069906255648387078724243,2297839181240535336186712070817,3793203037191682791815397776047,3080149578991026745310465465179,93547211801765015217582101737951545675854197955455,154868611426354835881235007183481543554,766318296228415364080813869386066670213830228450843526,83492838279,421300393955117050413429612229111035794925307441823700282401758094,85080734143383198392956350007671036818,160190229403954392283560048374942374838,766338759793682851015412557595035136685732337035877303,36159095574647381859258,766338757518974170334264391229285599906336814445992956,1043089252487487577575215483424904067447681077320350772537445241028326373374678034195608345599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1363841565335597571854522470955265096814737508949217589554201742373577297749069425595287724689686378732198167736922993932695779971084369641781147722729798461713697278412430277061394094644351987741286904930342961971380594269639405912134704938477909718590038501345047453778019226189444629608550864741197642250884448515922468266928982994832685910326861017293926692975509965041029460337364796397635258318766731571492285943724283374137530457409840649561366603129511291708395562387812039528169684462185482652743499306997646934378650762875747070436911810723472602468950376329339756809040985673259893755907351697526797313500891248390628809522659265344920158995974897388650039877693070076639939390754917872813750646333553065340332902186681475259008477914520106346673386335350580315535442611047635006053017693434885794035796683370445790356989128397440863113730546324860556408022203400854955857198494297039958280936887762848636283943895068743179912628247462008702441108811359099191835503027840617538576250741282703967728556955152908209269620675379924097829659901767177792202073404532969344341120903101089195170440184920641966442168033158476492351439137454872472529009936083696838739355751939777207355522196885366993712943583279640263160218044654463666498423465311010576074289377835100249370169050520354434514150094104336910865682481995304737161137274305442155473495275750779036060989976670630355346335524082794291946631708631813421873398190645972344423314191336124848695875598313511963497646376729960710639600785434248758534159688911810692960023948392634225972076278133499099023988619470203250569394719573641219039283754264643427343360114548825994131205443720511523470975793992100959602677994888458681917462954121070756040431643719229063899608476203765878215924092527110430643822071361967125039136377338329494100199926892276647547433023366107325516375595607296456527747103242206420748673035218555222875841773530565733827054230354604933376071335497314460573339384642872332685174025369621422511915527444035109083799334872922156895677213467330148718361178731120282241031014031435796571228493084493662914570731899691277839169662816318623507828314138091853405109755465590576608212664114395748395585136529359169945525504800442856326382286609642373954409502795147748492443905864575634853213644855523649816991711249806893003039644534832959655574241038440714366373627680736472814731815331770228813252061541634596423305941861003366461342751791741634872395353836324481770641873038651801895133788926525044663390235875490220033840756494115166721188257226746885425904240521823700844396109753899373784682330249873697278379030960864299520799373706391869440983423460919964847081517851411748157474412544346540474139207263402161075453356588587537939749507224471900765796492603844367074504612499552061380321982510410459607860694171361679588878577160393723740212904264382782945723983416891711441051821862011721521406255200865894003959752199391998798457232491021353820)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [373576822404965224622791710,2535609512109170225729085283359,10385792160302638583755159471168624,28272977318312670284203810077947054151060823910972133459914335718231907505,2535534551182082505858819595488,2535602251470486610076297370865,2535534551182082512453205138674,309521760077504764539870452,305895130102515090966093046,302264220266753909519621367,309522350535468915193945338,2535534551181866324276317560059,10385792160301605530045040577780988,6277865078067270490018278354551783066193218616719192759550,20771574454571847300544948117347583,1257898213499792219662293146881,2535609505025620501427033480450,139590177919436654624849254991234444822585609559300,696982703574227486886433140666165929942277,51426750325299422413789449275294731282013168675582893079534858,2228539928253725423486414691596,421299188653489170299335924412098793274953022825227110770294529295,28272923426401551852883156187274421640888189943052650840268811206611311888,6277811196886094801187613510559266774303128102363360271633,291384329783294536016403732,3367314186239072009213235207445,1862055270388235384555915582742,2179039251644037012278542212375,309521759915375181981064472,3723878398533872686337485446426,285341177433676756256202011,45749042318667342388509,2466271568626570575566047321374,3451268139488306865611925598087779895213541079667227711737046406405408,2535609505025620477231066160417,421300192867143245482279821283205339406357562707026973335596965154,3451190793341484803953037214220056093347413760754558156618013176110371,3451190793341484803953037214220050775948484430758083639526243608698148,187506402908060441290009986464629326610568949070351021588653717284050900448792344053095717,9637098279260937556721366514625313047085008225554590211366,9931337423107188217526169143838172410339806137013841829159,10004897209068750882727369801141451331011139770440412962088,10029417137722605104461103353575792198091405440833592368425,10004897209068750882727369801141459796295998349228648045868,3451190793341484803953037303548284062420686501922509006649212228803885,3451190793341484803953037214241836823286385006329217071276563674307886,10029417137722605104461103353575850227859092702110823947567,5513815960262711091774827919386321247221838507490230889599398347742513,2297546655961941723012914893615158839473863196059096399392229182324251022023859509,3451190793341484803953037214241844799628014442230746046363103735782710,3451190793341484803953037214220055429139123504462459729877054093663543,22828256795855792803693188991343408893517622651476078404916118210733465394532287978811,187506402908060441290009986465232075547627846471624152752290013516355831280143625676332371,21614088738214712134368525299505122847755871659243808280392790097897495323955125427540,302264220284781502168407405,29856974723800339718409384119147887,28272154979053443513983281590667488582209153707113783990252170150557195638,56377825827973983313271,421296174344929339008017980161897734508942894091258289740350758264,229719520423821942127828345,28272154979053443513983280858890699516700471975836153286182447446464077179,2337458097758224101338476223868,421297581519261535007586901104759087219563209376354170997933743487,309513494711057495492435328,3090490883059083029273528998948664033546395876959023024469855523923569221438741895,3090490883059083029273528998948664033367989915370778039337569777742382329390898574,3451190793341484803953037214323512567607900131523640282054231469530511,2228553225847157128277437029777,15542781570877197430878913880618829755877843971618255209263656385028676983550434811282,3723877189608089100496201883027,2535534550886862549679277120916,1911606726310214734813867056533,4248764971648666695385163505046,3451291176552526201284727638693923779045121774459302719613060271971736,85080896283817785163665322033730821529,372361697218184384223157658,642511599809138600658772494793726065515934,31732093114755835895199,411052931922660649335397792,4040782583748739252703300099490,2416724952245188803124068261283,3549170796561997220,3070215825937757376390993780139,29856974723800339790458168908750252,31879288760580645821870,2519867467297588818226171184825850023467075430938501339751122360867377080678161841,13827638161251022980858019092080544924147719602,222465965398034567656086963,268409573870074366037433782,31436620943808122166712,3451190793341484803953037214323519879984667801771340936095173330542009,83086567542025320802420306266636721594,2179031998088632935745348804028,6277790243337075895436423667508523861277093354251211906493,421287938640323960293982984685301685802606231370757391018423098815,301057360662522765765615040,421299188653432297788568958625528073181309147402333055163150245317,10142324030199653918863712181591501,2535602251470738818253036756431,7871981640946465838057168933179088857387688215750640883560719151798679539050273706920571169232203849419398609,2466253429425947439997687832018,2535602251470738844645074443731,299849025210910246934715861,85080896402679373814301015759250824666,285334978318753916881771995,2535602251470702782861632609756,307092691520710050530139616,6277847117308452327181179064843657726843846444172885499363,231605493588405809266551036797494781165852610118385469901427326357527863631332,6277679482703178662552021465761483260015692075850517585381,3783299521305122723869572931047,51428270734498704054327870905636713016292560809263261220740589,2282725268539565249998697807528059015685067815583621259637905684635366137369140718,1897312203476220389511586093463039103102576299691005671723952004661291772159401458,278652986882271148681481665958014481263556125959955261587795943509898238828021,270824916932271175287971318,28272977318312670284200815095136885421768285906122920568321868743912594935,374793864665728548914568697,231605493588405809266551042790748066465452070094205890763738399099572231216634,2387020434898185766802401926651,1260185640645902907242815131148271986925610843676155389,308308554216921876577295871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14109053361673040030039737795017498633861763310922173573952694588573144956682872760594941757386677690240129647042945878024348724183825159806620526528476429660833152129673583665063706691580412176921916283130139711728436749313650301106944357427332226761531205978694638846300755864874833431002118890722066012191007805148116816338402059573209491493231183975227567628905890086201158495504954238678937595157359251079186784474638776659835761043942021465029921151395465655907916730965428009222838535985277823504760843417310623113350910334796574557281832933881205262941722151260352700648892629673982500973669780562555893630754475706011784759334302242812890546665288399250184600644411750861858686525567902247035744623691260495643582697437722407295427893380668230963692811058704777630220714344109789430944382211716205901082458401571081109047754074093753085997499554252750885293681560223698882782403548409060003962163349012554107283185611213600644886231564446377695160942994772222824541869320205853068346505988147421411055668888446594101826843974765893073404885988588726885604464830886039167405075071727558961988204173782011900732986997326255747197394807329192530397402667062508871640878142999258851462995688418062504386198773452446578361615542757730888741363101834538855733010679236093081644070441038580774779624566730912516718419421369464950931358037485899889040464546107055649389625998264144886079792021063717749523203873603777423315292086227565694024686473202932859330939267978030163851025694912025189448574699320772409152698329282714691095931293967969324190460344448369822787434138499117364655305315066881931197192278554705633230544175718467905546183927639550900700783760420647542782715100996934917345520250962250203652382507509764745468223211046744444002825136977694473219744215940320078227730043619858930055841857068538609666466309961005449111551738519541289357166471539881992197942367069621023587308396962663339678656780659124448975300869042773430177278690679184597010207854457459142031711021740294033849138683050566450503663742183480753982244481214775811041832097948214194819188327952503543713974801581842805656011765973011477069243195534571185804773349992039471701821280428144469320838623176487367738775102288209930758375700033735540309429399551174876083150008247506845100375771781182139993014449710015668408875191333991761199465607604729117081621416301352326972072204715608865832501756397427863989643038926764088357237149893109486441633561435720813035157374432925330748992935708038349998155593163197899285845039566292252377033043047072203030295715621323005520395590413200866903676406040630247367470496932626699108463161234411967187994041421081425525166377614872276774157776414896107275874417488524057552734976414228099314998518055061025822405090453378559976588412753677642710128415422840763358932297201935387371853562375174013637619020239486909954823980903575614652773809881752715629875613697869431987850221749742902572864597179793306725509157597049788144681145886078685346848144487927438801994298453960948254531416311415624138212038943128781624878578623215306997372525254908020068064636322921242329382348752943086545804240791732115570362363533374693600080993058799231292233257824298857430638413595218140156560082811359246729663044630544734301244859822188600354057253520003073195110582833871464608668038991228984337)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37635303532075701673472,51428270719527079854246073157738308858114263923135265220468231,19391241479304496357148290734333448,34015257187777239829282429926515439607367691157201757864577789593146039817,309521760077484979773545994,227303882646116099047169548,264786191134557596234948109,301054999191141112865398286,454574852247034997724978704,6277760300090192046392175939779986173710535381790141849105,1257883702847082958498436783634,6277679482703178684333416586628199974498684845432660958740,3644649025912980940604503006741,673073237336756725070169423753213042725157212170666369255949409814,10142413177600879592720896381066775,3451190793341484803953037214220056093347225582987811680442193291812377,84415795567515961472821514555293179418,307601009191600197537374412210186146016442172737022743602594659633536461643291,280462238276604214234974962599506694271711815925172760002382806285967689915932,17039816640556232254009918674562183241630752285,377257187873423221346866332879474965584424897887447145408023746522642550824478,377257187873423221346866332879475143990386486132432277693769927709534598667807,231605493588405809266551042790748512518472318262088073654448086604962796346913,34015257187777239829282429926515504944241488474229059021121895569654226467,2794063134611553568989187277332412589196303789904351880359776031874341049951526437,2535592584786602444880757038630,1911606724244071301171686972970,2535592580064145890018564513325,2268149173217337386396398951982,37488107906035926081075,37192960029470453767733,2003731464733331161547426011440470208224833,85080896402679373814427116549086617155,2416735833167861145132461104708,3644784427818549221708360326726,1743223907391775113819480825415,122303742949633672072599960972804922953,37488252056408374025803,37488252021224001936974,307094019379952797156548175,51427829324890888611345267420933649518998545056217595240652372,2179007819572727036320462282325,766333277378483244247019442454055874832874329263709782,6277847111461732154011214412088380789922614231646355201623,3451291179766794608661169857325592354081436235310380163852981251743320,110348280337824833009084591246181799307020939501147,15165187380162533725189021808846531077207793246,36602375751213432479327,290167730046105242083794528,286548627387671304760991329,25070296340731054747410672606912099,28272154979053443513983280859381424817379866494383823592728600291756416612,51427755690266908698289157773064015255385020347619463629512294,696982703330828668123036808334367241248360,1938474340153056685617284850987632383630954,295011108070930515604151915,10304672444757948457363901308771948,766338759124660495059493823720374631405214704959102575,299849024291916392299142769,127326466628626001353760060864123063433198289522143535802194321920378432022636240180551300,2535534550739090423313370881671,766340951912508604738559369444866925665180899574423177,3723878398533872721526152502923,295011107998866309462498956,766334374129192001667733353031172295360425899597373069,3451268142100071586105861880278140307130430367072864187888248185822862,51428123614922396424085473801482112939494859598214261290442383,51427633057696738021292295008231197606746888683877242429120149,154206675261193696308501428277889605276,299840464822610166902300321,36602375751213969743522,2367221859996695764190116355748,2297839181240535336194228264613,309521760131525973862293159,147559724025512351499067132704340123305,33797804220431612354308,290167877674017455007473416,290175256371651340632727306,253903156500141167429844377892826783503,15416493386689754300513593473179410,307103759801262286407671572,3783299521305176819833069084437,5149771113618614695375374313330818104662360446183293390349014710755097,2109692848188682590625582423835,308304569143664237196779292,51428270743479264813052908358611336694975804500607888950435613,2139382855178826843498389610274,299840464858430055638310704,270826244305052601908141873,10304702155318891306556471733886834,1911605516941655248017153761140,30507259837898603319098197885755253,6277847120231277195881396818653923744458030036334415322998,307103759801312864211083129,299849023751484437014683515,11419032457894315780409730679473643580277792640,3783299521305122776650426032003,6277679482703178662550027218010672670535847331639834713988,20447154954256502023191889649475462,2030458638093624928917679939463,276871612083697178998054792,2535592585820304712929216012169,309522350535479910310223762,265992165457110434098880404,170161873905246702460382534636181299093,6277679482703178711558664396294849301756414108110243110813,302259497341767516307955614,32912919032622482005919,51428172618857819336701648030316720088439986150933744953204735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 32943468670844758430500453604206433814624659351143507517573904516168550809766979791371299748707753148134105429234721279408444882386161910168032385138126377630620358666918790225879400879350406893690172120310401007465994310914997249261965333416788375154639628575627548384433281086265550091962357019817394376334954681726893442415054758165793413002115787694439656629484820364942986513335725981985362404895019602017899656244791728288261473988609981834220532821932903181011074323454887125240803821508016397583091297532627420867001968093359329439737628404332757916490047633296574921436784747476616955754714720384220964413259166832744751077846650907329500984331427917188127394801187966271529800526269093148642620155209481506689564240092727676191591936239766141386285895837386995767711390051463485898294737168154283117123063744919658009888496268643472360615440513761000273473607785168621561065665449157654274728239950850340305241306527338821037120068212700191339956141043871396544465689298675576630380561315609427978856853367999115015947573810490294066062592301584230906416413921652219279829485105822955713739347090438327338295708705895758022175153198808795582920822308581126535332008745349188104166577484938442644404360168797757921147813431194487278391580377721085028483218810704838065623156724619271941217641112949125257922697269024587052455338457399187295039197037646563391997377421372315191260355891377264359945315600143509854364396145952613025059871366896093820949113161851350687244905204896618201330706167488931918728126413764089104928856855972456010831283484738995700628523888646274225464749138284322641001914438887919522193108854243150836349294824627582943841241508658089919594579385208279527264579535586665958057050910595768930646459238874608848269721140572696573378097202014921323722573958650709496792033634959204843000205524342855173793351221380252798361798328333223630130190985116513681965042223595127151368220351102314417217393651394447504508235766144200200114530313771120117113777908642469161129551818010174980626820073601098739324518354268162371587802663919434591944057008985747905504305881849781837653992609296499759774551600430629141351354115671571617810145792973860967999961974248642085337280843605394428959867480308785743087671620024228146204013563624059524686129045269885963647166213201922501448347620484574279926158187325631706695569301487264403484415145581030908617764869325394082733193011750148506606454515946586818960342430558084082297953523793770530583052468615631268256760910561773382044942798535382152397131238803756029193679918669209297606519616784984237908050705452815418002681205366971426520259540899254216354679313040252911238244906628500171617411335211258681106613251775393016617514521146423716810560619890439930667380452766808254327145511776413698585942433391626912748644090245371827596796878792322114233754658579289903092259948222892919969785706677360406986460762946833662765364641541058961145771787415829246619193041079671852835689994095201707490442569792461022051740340425682426782488497603769737222877246374594151821345698016765769913158329878324137032972493342547985610634203856338678891768867765936128823683982553894468296937520884897698631487235580037161768672178692133635148091769555386345748144457270883221372788428046526860804548082348038337687689656418592656113717022008528484543354614934578920499711224)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93547300814183695774584823667339364970636747612162,1197922217236242614621515755420063846768645,6277679482703178678888233533958099338593902757844224450569,19229834001948184766542715505778702,2535592585820268668738229018642,377257187873423221346866332880572117728375957801868082356834874430792300437534,2466271569954772120498770583583,766334374842892071270903583773711453182347473250033696,295009337021345648611598369,3451292826878363671613752261227781940203747339679881496914113374593090,3723878399419406447471489753155,37634745028551598252101,227305653569562776970371142,766333278136817475342565054256709719547136130481004616,308303831273901293109583946,2495990595001978371718526410828,30830530399284500837738257286864974,30992789678531565876401078630064207,37635411631660360900688,80425433767252653926292993715573760103,2535592580064145857029725790351,23204007592447390921342438517285017,114321883860980586859363558275951435986,309518217960358054099689684,766340951198710529825626253072197665653813526094291186,6277802213399790467529743405166876971205698648192083960051,51427633138521432721225193793590772288405024612844383071772919,766338758946254533471248947544948591229284042195476814,18824057038719933631408865756586319,5554170308603825105056227115274144124548579622442290218637296265470313,766329988509150186246713440607800030763646930048655771,16414655278692378278723576536991396232733008287,766318296228415368069065823646558146903741539024249251,903974209010588070967430214778590519933714138139238821,421299991901787041289680935542068732846089006989039584169906545063,1897312203476220389511586167067728241684127443722415168687256069404425569951752635,20771574454571847336582541229400519,20771415959560454656404489338069449,75733233110970783693229806312464214093574945203865174567952862,32765363096623896240608,421294366539629547644448666302066492002547844742397776995048989170,2297546659495716740639819629722156020581804521311714592386803900492582926201266687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1517895712348294857844615958930499617144141789466790536687154938274875425034914922241866523728000309491316548909816319087388051802547101666243110388676895574886383888398724777076819809704251593361841052287404908572077594061651835279453029383067969928274185444338252924033930916569003922111846147899800882584191951064834467168602132577654301056032690817335162856822923579638497109820589410524632518841581410389873287625109594191062227580951862383624928047853529567607599215297198490109780040124741407999298518583969494889333436815385717754467043027758680554201527322721976029075216180884595547934263504327398588530636856931992760417540660445331667694145313665717698103288732197720311210213753039260143622335015111900133858296081515327841453240563929085918296883860525517025666211743621359625076234117884994866722429364088946646348031788303603681763403802669258777371850777797607956514440877879091650020268958055558708590987969315581624697901367852897245610985954587788488758704607233248987096206124300616619270903283954341438810471048057949201321331927657562220887958264996694228949531626266568049988883160683743371704122261349743668352965880502477241087134817936814878141712601222898129913939530630304675715346855825706322428266045162171255917450667375948408973252735910316895205717594538508000377238272256142401105868752377807045276114938618640387277242142885328764524043591895082005641267160690893311285079713671963426304728036797270941441349190373069841516195851422510692469745114384837569241264763679784118039308396461678438419734982947753780340754742164000384948800750933210764143359579748289285456424689762093267760906268024291174983033295332432387162129929657976245011417508229651839543110304874375094443679043724686181833804746572861666164513912221575891169500696303492979832627891834772583101498704604650469719958781517710418892639627178177583777340904404589040249204992422781509542619735644366142768725425133068562738728585581593277522765425329332256325140688234301271820075161622876721063042191545490026559678573431843375961760392446241669685588532456561925824553292273407309021371007622373491161353184376961387633033997044377711416554955701291015018061784066316405747926305458931967555442846577001943499607153866444384588082705911922461101799693706633017974352527339123778402405245037460674924724147634615397008724137720471619061905540427407391425118538607854957843583601573977331127693976067085696963507401558751571006989260622690709903488936715146402738459766349364198227132469747037851010905417747150476593954264603038632032373313803592711625369959051017040345921340257389017025132149160195120793241077157947154892443004279936264959346645651994062413004726164584087805540734972900846166118685826819384191731370604128652862985912890201349253034940281629042292003537037867030885283724243931054355526596828674363356506952875824850318016046636746793494171849776677023892675220021959582772193082408649706167751441747170261865070928)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93546141175433372182290418251252915198878985626188,2179031998089119331102979891789,24989077542822274558659703529972302,6277865080991121192997628516967132560333489980740646347343,16772011610451488073078474793501454906436493905,10385792145795528748373012304929362,17083372730348448375021613381320270106566730329,20284727257128865654763462301917788,2535609505025620501427032957533,2535609505025620501427032957554,22717259503954093588206726867985035,766318296228415371392379261442791550692268436064969588,309522645665328900048003959,766340952269255193700600519524453154540691439102600119,421294969141396144765801994537851119908798718974655560793728623580,332930528712268053005597495557957774744698968968738185819793557528237567255522,3451235227187350896454001707142746808750038858839726711375340661777380,6277865070393851676146273298997330276546902312596895310825,421293362693768419977295130261796043609007886605811104763566498795,2727415747956369927077558907433784095352571730495950825525639785261096482173756415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 35931023247367973110130613909411699588984369672520401501395285120157335287008734105650775006372683953441625371293074804380096484374873614806470990001080246886900043059977807769918917671531109905179452003494172020533620933279433658986680247376272090461014028061919627317212280731911174121907093650396678026971033643870238542334459999536874569139973053896211061174641037119633763877356422543454279678761508337573052535480159980473633372599537068078435488620399721028940372946097898445471217978996102457603945203061598712925947198875718769324961044662776334222813250895936622242469233008331133982723116288410457844565562835553232728982653089362932663375106834678890791093671902811743281789928854555087787171729837459659286472619112247021360119432823380764020673316889355006307303398707110676754753725235581273500722488871632917820614394379759134369540565428101972029522062334487972112778053978095435141132231428427450845394123132607195402977712309652927952268951215390840607286743818674741175422284681586082536512091726262789121923415626192121628348820748099151954383112078575822916817732216159041086346957361643890414721221659640537294177843851908829217394851080991846630853191034621176935288793023587804642991602707112076125262433760196959100691803134850409465143491631235959545742262060366709391200060223883791801743438356114201457899861527533652637579974100684191808462818441423346460381974776340648327541607710682291880463803690381659481073716901451303776058429755093949022493046140688329606784943945082045161517466728113685922030698095106811981152353157172234809928217428730405670361693978592316866174227484063620024462138585864867680094893326829237969844374045110353640007461613374397439406418378026591461857228569238610899082929124847946382734023083994393172807740366653175305341643270488771827464122862177912169108161013551163794911552634363178985196079128578791144574937763669496912037382674240798042206683929832989681891524150518418750344905254734086255159840131048208832738003022142205756646628207678635091230828347222245823024743656824592506567583649717195994768198972534594734802391721123222786169988982506292252994167131313391108785478384917593254368255826762778113219217457375548443952734050878928487403058168395965739363546562128167572174491921025247181421596162239755108069482084625504244035270049434827046424716863949270679910050142020592713842697718604489753710327212462121816834772804946754666575569703177378293649182331229728924753900488431833997183080247464122120581256480702635908298959722542702583450716085967448832280350374365619051322210139684667637764548005813871577083118166945169614725113672325738187441091184170547005361989441885275433518373125040746732769141576314019768693741763066758233228289318754598012810116334716361943784346511344258890631473514733691840072564339217041190)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [46051902816579983074568644150460463579920108611231675197088495064186037355,51428000925478619121541890932136815605945776189678464722674898,1257898209957062497617536918767,421297580415718065624999750226251255744593393607145025094703424761,127326466628626002568669686617488564082653252714121370212657064822387720515282043147789577,20771713123199060358922417071891904,93546274979904563366029267465562551089048021509625,51428221643747523401835453828363600515264965957810573643490813,51428221706615114420541047723649671920554653883472318746207743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 32398503506276713466289240526469068761785392735148298409083257452228584162972607883802167092609940465497399280980367232338888774590450493148433375051481599784484563613484723894647603384185234547473095966018766292569028893359539375981533880268838566205214185300278630564697346039542688494478534197764025564224598494246206503089641348038061065354163958572534878142147524908237510236854336474087604020556226369715560670114062356500048792580458621505510112917346785462600173382145079248033802122397110555991647398772933377643662758721095491238171684392683944832392640216211123067906079446661597794759924678918764737770544553308643030117554402585892169883228652255476851080105287904796064509732983640581826394642335727235500266179251153533760705670291632150190534702517607964512313735714348472713577383863860262366135356793342861428270060879672185916667650727621130250215769812403018602093894735024499247791827274912591513391168293945464580368765737611245998716299496148315985855151362316558326075991595487902015828523352240469926611236322341546687265220720278217333587654601592019284415519618126717038814638610849385282221347235532287774631163807521203792481931750126644122957103242977201349256779875292044038507125382098278285602346469262363489155481820565922067881819642931095974063854737941416241576415548692223809305802558466574400861177455227094970082571274496151298685312060542321225441231689911996380056776247713880662982984865278859771614201106808889132720154469996278548723082081238135521981353868307416139779182945138481953487742174915184169768152233046260935925948848042278492100265342380437292530004112300916825673109297838620957632097936250775191183989051064020576633785488215641603600320499341176280714488306337104108962390845770837975305838615492438716251787524128926349758943898262500010935334450799138581466400236567933470965041918147358583824063560600313710579273185482313469217556646237773553609788832291388896346517349516711145505178315707632190587684109070888269191052330365266315026335325176280477501623298606484418237690244670757568451555588526442960934345554163298791287538724917794383028877100579416039212823340966555224091735522511724589987256678677793097907666037584728443995460254023174652996436378239322141151737359342507227417176619545592072467843057031702488328676010130587072077512520030416342053520321609846887963019440859055634684799641845285553516168234298378778630486191630590495620089029496639091772232918818338381436361942355719990591759153361025258429244903628079313020497279738546708819964387830977125320244761736228063083941358320227759471592999539182874719633420338451704825368625698503920940463551415672132486756398511951898884824828908912350575417876247896005462412192501198780090352702763771668991477300783172468162523048791009060289105889797043815849924)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [85080409565408418376039506800398018135,11419032457894315889364171943706139312673662758,2416735833167969238120587765544,2047298245255517245697725011632884347086634,85080409565408413800796561580231370541,2535609509748077056289225484078,37488107697127642933039,374785746981441204195141424,11419359132954649645652629470572175367807051569,11419032457894315889360543690507769528385414962,766318296228415371392135753646617151314361176331364202,1911606726310358865399400900510,51426750322304440094264328961008334466413959609754408490084351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 821662986723393498398013730558131690693762882410123346657354042705286551725728397394830357037264892952407219800262422723588793232843019212662810030951481702987597795679670793340081926656171308796191445839340659984061560462220633490957600644624787806919771434152146136673559841083877322512875097203216469463660050446601946800936057702452304831246246992300456301900320986103939088051072115559894950313726668083685444238967875622442797626270274367321375187236614121925055263431824567777594483276835245570431677931961186398769739471593739530678648666727639494401889796570639156748019491082897789539805949280807709280258728078742932606401942366420436030341306427153486966762844930538934397522185748351576399689610303993509178886844780465933009709646782731802660752880301554481897886011780052057518708071108626978060260242678899774313627507257820093049041920464331044681433893890663514558308148842241247771164116056108787964583193081383772907491127636718938543571883977191552934329301016107729847642362994122571586652272301239465125340308555923173424034196040753399447844761394453929470433822436679429955645532335796231486062838136200809363312327316268933299068736575611909471828589182693959469759255397902028401684569744891032700946783928009628234262135042857522161076993997755161369704493488408114401683097589148615865882189612456338948776684851282151397687489566177347289852566220217385372861460092206739405692338883041235214272921182191024453219372464343325402687553790325036898677222507801067113554823054276088525826243116229533567717478652890878226736125587572586483666535741097853022757153738283187923231354284689048416599223783126150365213019538995784902525708708295632328144855426578096995775268161548091702442981636398368002880094021833675203137021150365501847198197783635332202869448148233400171292024898632405761235916595221552382229345483419527009867669781236447198231291915271569225070691334111495572842592421747588692736341533747857745619548977544670661383598116990048092540636415995112339483430571884509659958916603527393844839929577028113299388584970360463897397361360243204318982855568685773134660785153531049561344720299247252693028972156802034515977127834796840038138391247677440848572710755951320243208984664958002414268017868491881218163234940118469700299723210876727011924149599508538360669596348209601521720323069800970785810850292657086269728916011605215679764819817428689827718950997727933696687673027175041823702372302106084015645266819222886762760358588788569723435211206229477196568525579180564165215859666312838928047738150298514220156515192855923607395657564277132318190652714140471349160764655444742654718013416303894923033928555360280776330538362696658039282105709324271218775592476889600788150575943647096166477223076616748643397432119941234742445607407145582933113360229723930871860246195798647287004433277800453)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419032457894315889360543690507769528385415251,11419032459223949553157872885141426749763364951,6277862078334669251945671067720115710150986797217136126043,18778229354801653891347515288280632013423716457,2535592584786602453675776190705,766334374619813840553277797171253843728940423592683787,51427804697197680510058237718548738560190194885207264809330956,51427804697197680510058237719035526300243811680410246302804237,51427804697197680510058237719035526300242778356497343906720014,6277805197420624688877427215931360920971376798904538769679,51426750325299422413827564888155082523229191479123987064563984,51427804697197680510058237719035516390677834975381998840195345,93544713895070235765641581167080585998930739079442,766331450010787515820241280283699951608924712000170259,93546319581394960427275546909631341731524803701012,766335836478393763061583611490627988223587662614112533,93546854799279725162230953438866738019593050532118,93544713895070235765720821419738490198354088569111,766335834515699508528995970578451644238244205433334040,93544713895070235765720814164412468906720809593113,93546587190337342794753247756692548551479930530074,93544713895070235765720821419738490198354088569115,766334373014062177626077707465242897043473220588939548,766334373014062177626077687653365384319079211941112093,766334373014062177626077707465241716163622127025924382,766335836478263094632685971120658052374333863620913439,766335836478426430168808021583120472185901112362412320,766334374887553451364542915239652398849974560657647905,6277865060527600554232321613365977635335129756032562506018,11419032459223949553157872885141426749763365155,11419032459223949553157872885141426749763365156,11419032457894315889370216572804212458547194149,93545249145625430957364753193973374759078953625894,93544713895070235765641571492426969779360232778023,93544713895070235765701009543406645655439003756840,93544713895070235765661393043412430541845823891753,766318296228415371392298131814052482926418955827816746,766333642263243512174618645239326237969171806449707307,93544713895070235765641571493017409704907014285612,93544713895070235765641581166194709937828453034285,766331450010787515820241280283700837484985814286215470,11419032459223949553157872885141426749763365167,6277679483068777150125435085871570491490489155937858103600,766335834515715845405840454067122841608175674461661491,6277802214130541286195195513305830332965766100085298833716,6277760304474964594555838833990488569012965201477679589685,9637098279260937556728678242474790753710574870008724334905,10029417137722605104468415081425269904716972085287726491962,766318296228415371392784909634863993570617898487392571,766335836433596266033086249285440411882888155593320764,6277811196886094801187613510628591416502568937215124449597,766318296228415371392135753680470617461728759797655870,766318296228426261757997833705008547428852626900789568,766334007638652844900348196158115827530934513701366081,766335835942979873659660201861442036550435697560267074,10029417137722605104468415081425269911800683961174112938308,6277775275366986593659881453436072498258077047022683564357,766329988509166521794167639336255785378972762042149190,766334740262962784090272466160860577920729474640783687,766329989044400740112514799770895014116827096134592840,6277679482703178722450358593805965147607137183226406512969,6277787247623024199083861648530732905120757896080143034698,6277760300090192046396828237765233379265698706501123057995,6277805197420535480448791990435222321056785486988908570957,51427633093616794691225749646557434219214319370948810601015630,51427927425548456892750918920102239255669488485973419143604559,51428246187627267203700507101322963062233122588377661790628176,51427412378339218842510497981628569302478829889828223360313681,6277679483068777150125435085871569282564669541308683397458,6277808190575888734137968471492621996546512087821013363027,766335834515715845406002733164292195718985878867421525,93546141175433372344569511792501401591888779553111,766338757518974170334832368037341436644064872902306136,93547033205241313407216083306761279977226748963161,766318296362252514343896800969084665794696454585330010,51427927425548456892750918920102189738067917286935205292419419,6277808190575888734137968471561952683375465355571671476572,51427535013902179274338814712347686685024888040359805821790557,6277823168044891108683059529086194565946035300749452650846,421299389398118119908116472372631578941441374790143525316776569185,6277679482703178722445041681773307882396640877790700644706,6277811196886094801187613510628591416503109397757711231331,6277805210575165286357275242104101253424738086675746793829,11419032457894315889360543395287806754994661734,3451268139488306865611925598109559960538474818702693042323269992458599,766334007638652844900348136730948279500767262821198184,6277862067372202671828828596747505079189397180847903615337,766338757518979618175935391405957446186777169743980906,6277823156352655002585180267589315524900140203089230965099,6277772272711605061153534162351382990760651442182279276908,766335835942979871665574819268824407149637740124318062,766338757518990507876696527341659384782016087888111984,51427829324890888611345267420933649527461025793519999463598449,766333277378483244247019511778698074814169723614669170,766340949771430166689209693378886465511855200390228339,6277823170604124703896995353112108923180391904436825762164,6277805197420535480448791990346084593598977904463712758133,2535573237251068093547833895287,11419032457894315889360543394783302441659410837,51428246208577892951831548448466444771842216305825487445698970,3723878398533818651929459992987,3451190793341484836882132032295563642536165743061491136580375956171166,421287938640317973252213382848578734723440738057795271183917263263,3451190793341484836882132032295556993718443228519622506108810183190944,22888965198737846837177525137180321445260642243632993393032929982326580672837937244577,10004897209068750882734681528990864965010952624536611596706,10004897209068750882734681528990864965601320501285448198564,421287938640317973252213382848580276454010402000389683185905445285,10004897209068750882734681528990864966634680473771188824486,421287938640317973252213382848580276345047497074738249508831537577,280462238276604214235244717743524681363255430547584639187313109896149764024746,421287938640317973252213382848579059400472487048320772636075764139,2786652440900365332484288568431652277875513711415134612972413988478416010723338669,341072159986761910277270155209009758130214069138805942188031223184013554133423,21614088738214712134386628260827387160949685708841398590322915748512855855037367331248,46051902816579983074601573245144609375749870631535932395407143031867582898,46051902816579983074601573245144609378408326623105764141214757152428272052,3451190793341484836882132032295556994854238348402712385362830786079157,3451190793341484836882132032306461318746267347162924478301723671538103,231605493588405811476385182585366588312084227419805199196269881203572513974713,81960117936691207231362511085493165816342118900471207243950522,150207160177326443128504617312769630248096457785544897905135383482638541223272046920247741,5621570168039548715161324859026443569896191996776423162176439726156223,2416744296976998177245586827726,421287938640317973252213382849909829047575923247006553313121380815,3451190793341484836882132032295556995665891310061324180224396199995856,3451190793341484836882132032295556994854426526169754189636202488998354,222465965397904807567206867,3451190793341484836882132032295556992176890956078344424245593345501652,696982703574217583366856853408537700706774,2535573237251014023956775545303,279812878904908067903166835543838960090,30992789678531565426005931521190363,270826244899602522196093404,28272923426399542763390260245720931376064149911515389547720049109511842271,51427927332760640941886554449186696597388809273448843374373344,766331816322898932927898571386348017002274656940861921,766331816322898932927898571386348016750073077808114146,766331816322898932927898571386348902626134180094159331,766331816322898932927898571386348016822130671846042084,766331816322898932927898571386348016930217062902933989,34683500108955326228966,34683752310534458976743,34093276356190658505192,30256281531265033841129,34093528557769791252970,32322316867520503622123,766318296228415371392298131804376352417578258696972780,26861197825991664904685,766318296228415371392217002174428950497166131685894638,6277820163197257120180357860695981437922639562964219603439,276876482906941517497281008,3763492480381408760679576807921,51428270719527079854229736280893855073958052336842324414179827,51426750322304440094275225975363351095478523300856098524113397,6277862084545114546634569117619021159701390748291658295798,421296576079449385414702018449097876095048553496578138520321141239,3451190793542474698048105771524922149260953065912169431337396287252987,84415876746694950045612314105944189436,249914336579042632531460572692985195005,1897312203476220407614547415745314152574700476584018146268696571778512290843503102,1897312203476220407614547415748308038857205996777930838485371087425214729987860991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 352734235162957453934143364829070403869997638047286983283452080857838242012351519854822867433359847594988038861718396393370479542053302774806580358070654777378685975665052956326527398961215792917745417296989948555393389672608754713315732618308538680559244581695638050082401263411525163097427392626841542829486706754343217012320905081850083253085601577685701484056971837836540048548276298365943125613717388017522752502546889193547940908019428873595252672015565931873736140315197796866380471846167729004547472706244901377943687170130617216695213091330982931294144898122119255123067497994454788793205611421007329027358760220519598501108465584727833274521287295114134975253487088788986872718981105105185247889787041615566688411101407242200042557437720511094338760839539601827553441129150609129900328353111966725831879284249592520928598927716797380434349792396979826985532095412327488326243165090570115222950328826173357317286542774395942349335705544034376430348408312281374572872013672280447971530882322249646611797814850181386660184509057263090025477455238782956001200916383059988244642784675976352046918425679752711478584387303717849823861122521734255694492102726283228989695655852945790159457787519106769060896873487812254939625369335125788958367004247871169451768584847935322350616075586488701423954840792051222924276284397601348045416216484100141975999744562758803421047868172582671124630249398117543332611703991646354346804538689828482975602737040397318559301277087581858470030621420959197597791826287496493705081985103330495301384771163188245289880466975955548969700765312151885688044900696438158429690863113177020038393881402720208413106539958778227951020072808606043953274838413635930345042169426986611554015007137684981022637082280487315527033051963056351080914342069125362338810883474605066043670943461694053746858553939288563514021426309575013756485454075074925361972795061536710779729123160548131370132277144734269150537197507961138074254814803693606408117003141942416957772720257136576084795553963587507522863988520544350133966206359928837183703702225215727464972467651200541481296682071527947077108762073239624845072384380777526295312610303436622923399382289951242412254880141035844756399800058520462184853162760478744510905171241071918031415756927548797062738402156941103422301251056439031805725076246104355715211492902526162238809545704708775804792372083128246743265805287561152040504556133528826537117845635301080931548001336441341708533138877529688532730577402271828248125709303352837252345396339284807808044415009956380123645732447967224681055058567571127611446583295152394918520706242878101984615896569158767841762823571661369809643107190682559163301041523909290778695860647003954468410300760743590954387334746374319891441080387075877919641865748149413412918365059322725236747317293220756534804685575694524777710903207571624571378604199680915181221602016997405413368984189170868057511710074472022862533897753397030019276144064291386303808171340709405735267635557122839052934190498801348709370098983320281291801359985091593777658391898843404845422586099304589547270181978757851064068385889299263160708786212063510155322734364194158791876978429604127539202629500882644770065833333369703783469347470581436909862283185548238641651738339305859581970766678272141475183854379223742043145618444514940790988234861027693808398785704442248758378657419333529011136719670181203459291639119755372574266008133211343518433705818707020960022770071263351918999664811717818311924251491027300082191809712606731759415652971081582099044095688709267581817085041673185050450204786535948956195980768706538007753170344)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272154979053443783738425608699143511909335803637396461594595654114257409,696981374102783355931824569079836967971330,3070244840157428127490381031945,11419337386787721847617069911067638701655337495,4248752881947676631532667873820,301058541290275639657802280,93547479525042272870495137190220165260991312308792,4326845520656268923980413987242305988397312576,766338759659878379824228888070463027535699052707850818,6277847117308452327181179064952602494930057981509881965123,165506330457177641579229992759609928264,421300393856989426677947148685527934180310551326675082248338156109,93546141175435366429952104410130802389846215502438,93544713911407112610204310090493066214460049730186,766318296228415371392135803202908039549206877043043252,3451190793341484836882132032295556994854426526169458969638236672109494,2476144861367694263810945625015,3783299521305122719464814521273,309521760131561158234909626,51428148107903516286526661208750756191662440855502158323657661,6277739348002719270572592869709760997837035730645774904254,766331816322898932927898571399647972085610639074405313,766338759927525437819781166243960780424745864148691907,309521759789221615857085383,766333278002964003490544700278428090524692820220324808,270830672550521378132667337,231605493588405811476385182585366142171921781308831236136543404162494461291467,1862087911828140880508190337996,51427927422555301539497229743621043200664969662679855444405197,421293362203354880757845999471483495952916217965978443925876517838,766318296228415371392135803202908039711336463628381135,766335836478333873365005526321058434292679671408896977,6277802214497031874352623735137285011743170175880440196050,2535592584787124941598073859028,51427755765104927940747989109666406544246523215526603630455765,6277847115115664762194405457047353858132625503630996679639,2786652440900365332484288568431652277875513703439442040481097662418442715762404313,6277760300090236675111144773148015085575711198504681876442,17201464286145606377764962173070301,51427534977982122604405362732477421841393203746934301226576866,3783299521304600310704133352419,6277823165487263243353979422318899555727885537599328496616,766338759303180795511114008496776464702656458060606442,93547211709208211415086852975869132162138167978992,6277862078334847755912569075699831356418480115481421687793,51428123593971770096243951637884397189535124097482560632138738,20771713103859051582585902699752444,307102578777296004768017406,766329624471916239843650567576311573170420246126144511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 40156883206050459567711915865789077182797239712415773881340174403466225726316553194255593284472821983984015306030627954627643637632661479083008403970324389642682263768367834358454835194261103991533256139352675189966681924446610616454442946023889937092345290333187153019455122528854625090776049052688512330777168991020019536578111735319394146305554379006384542165016869435792058551054590964951888346601952580323873085354116152508740349972445815067279570804636909016752837660867137664241271726123262431870531395349609029749082599016237078969932057959667192620132214378973263718138397039351308071929520604451678209718970270387000297378645192060076278304107542113708172325485112209775184384981975954614815775006434649925541638956484693376087230848585162272096739244558510680333597073048103318956954207272823446775178831620171459552933265779202184746553281188248162799886379887567858831211280475295819879999846644564319613518312503963301495811219843993167832548450370307536376677644958185366073390926076163376793500539102348703753079401071267125603690358956369924573251089782056555719483114199154895518719807271158348633826407051571492627484563907561754125548428891066631062167460742146191418573019210409532012267288871948604255449831399514816908724554378323508355632985564803261250937951343851071218507538216212386280165594815487097656249311526031997229320912742194247089056301088393050038808649200490400586285992557334199806929005577836649302250120872852129958661047606992582789362361954355571126094861746028592584639841136292225976017552706076995648549046420447664123294650217529432509593557478085134194781491134598702242147826348290627295925775477831239810553790625707197089215294438775803534761930392523877106273641812495324147805205769629112552658268006370319505493931799056391287728395442657949253490860878749118746474034787825141108239383456020348044581247093275042508965952182401163358395420559542331367695845910344554344232946104637270357932574705248429328501270544369756725181987906799502870147953086260668416810965833950328589033319070352015346419806603711080444120511680345432261037854740562713778911299895221837416426638789084849763831899149448085887618693848607310296416350353520518215775722178903826861271414995042821835574913611520881023198168902429097154679922106732362468907527496083598104340372799108788250529054719347899604112559320357965977309253331159442973333351111640366526701432455857926656463446991884515566331458464143321576127193203263802112555000160905453840216583953072001981737919876488011940710988022036821046935439000165509404042881383637556971898170516255636005936781910357260914993344802900977684263296361483172751568807840861337755953759507793880126473592822806036148769256342226676466707410670230122656176673150627251916761463697400024095634719658818955221508587403780587059105868173652064579506807107431362025093786554984850614571134108698987517552673279901674773361531866473208356336365061166139084966462551180181130547070760418568228606477942970012695174814300685611345492)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535592586705838449880407911433,766333642263243512174618674947467558237594874033876030,93545516754567813324842451622592430366634911607953,64475022564176752030557602448761728148,302259497341767511475596452,766333278315266993073775919521990184234991322257566889,6277808203729626483015921144649900150571613913813465050285,766338758411036648706676271241632601172116375845874864,421287938640317973252213426427987653323540645805846464182575574206,766338759615276889427167641787391590485970584128072896,1897365582687527818767775221105863683628740013570384974704097691374824010825477317,421299187917798509712548766418422482256313583023968386237284625613,766335469140290175803266340407313792085376960491302094,421296577035843346936215538569033865311379606883581478702188735697,6277712409604673824512956300388690548377204635858619477203,766335469140290175803266340407313792085464921421524302,51427412438204152784630945140061603068717939838197216046361937,6277787238488505166742368329052125622067811019604819848532,28272788547674756277423515528838801566483277214722539048978760410573090189,421297379548465528233534854371397436797041397217117878143887486351,51428246196593578499851194956330905800100626492753363865054698,51427902776911930328517492259759996385580840322095343623089643,21156212141316968422038791339797148244706005092332460179107132983529031425553701163095768534317307969123502139578289467371007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 13020513148703933683622193188560072891169610757273666741720126154994109315006229815377652490548382818054021070956726246224608418501132439873558761604934101559820160177582638535054364716152542015398322170249777399466738578146914667098575309674810724345414068830448120332452644949118812165835114504253318615376519250751321102051465156558493910336136979786695105789061372035771592593834573947821802130554166259110564012443036574783255668195182001953914960419689518876352990346436480358703545708944241327875894204369847907436251048620088170030377911799089319425186780257806004543916255354294953651343796271371584162244027803824082527924209675415417945126462416878901447424060131550937143819543980999781596912232747229685485501112050460060915905615650386964997750496822140020458834167969197346740344816142386685672576080405283930255266315001493908898141617272047915242003093550549472728572332465124800918164121867954254279423804626257001437969364686921395297852594406212319067882087455944956030703104160278657371781994781266664168824816662549973073902484795801137153940527416032100290087871350166934332171385447572512890024462350096876571556629542841781627656502708208989566873911691071539752100265130809759943782513397106889199749153090368243747725058925288216466047371789184577503105152184852690831866632352306374161046162193111654133854432943950121188711619341308625125000550967517101317398699235869873572098944330789513789503335242544297733092225381801729218560536784714955688746593599465468322182768686798693202504564177311790175456598181638515649710415753980993140354180208515971828093162182774978725836896528162162403898927866612593290209497742743173877997171118401658536658443676792081446765689966936826338260890462296096998630098224260971740355493370877213964730033327083312205797475589481883138561636175053940820021635251636455173103323487154454342960192981782185028631644971482024873712476784114488326436198889848493939929167409001233553244483986314569730920083354248167208082480803615272459310638972430745668281653279251251863656074879462363588211972980874311088262138420289826664687429616493301458981055029614654329742252047039654222802370935680389324293983868508135233418425339409165250989127576263410329711813381661715764555442597647489316207367534367041007443495067591461943315934564530998008953250423369426096567617804312415822968366021466053086809063166322015159110117959181177780880138269784635163651779285682112974223640692877231607193827620458029741008767233322266448089116386473883970072264691081351995598924429010855251656080086155108521427863033575752989752095955462404164881937389336841519166974929828554247222333536723670801919853835539644938400259463309233433298648435153068572891367855236816623098788199701548312219506255938058607073115233452521461329844715366719236352834255123202197437218527254091667641432241696276259150163090124786)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547479394373843972854767220284316007192319110730,93546810197789328100984660694252171885420918222439,766318296228415371392135803202909072873119779439128169,28272154979053443783738425608565306364969972324550320034380227812315770477,28272640300878780697095362824663906132459146218252263102893085571107139185,3451291178159660479810236481402811456939911428835880896138600905059954,3451282950636873798941641713131380896732993165375908261761269290643065,51428123516135114557072113778781833373657300085757676713553530,3451291175949728275257644700773159986753018060224979040481694904102524,273244834624853291473940100,257532193476997654453530245,2456335406429479998278134050439,766332913118111171447821117934274923355628007266332296,1897367391496994648467512734451196906349648372797601399041124885949903046821326477,766329988509150186246713440604171481840882626801839758,51427927419573839537506686406801088114689230781979949872328350,6277823168044891114130900632178902332593542242899319991975,2169128477774836288903786933930,766318296228415371392298131804380781059467156492005035,25151356591633120091309050243624623,766333278136817475342565054266381126104053163878657712,421297581102353893991588950948948576806216140601620889196710735541,10304702158945668765400359257484997,93547211872543747537137315438288943729386909478693,2060180081139954184440602865447,766338392143564837608210202873479117436933865860804394,766318296228415371392135753679258738559602742692425515,2535573241531253212178801405740,51427559497910776369413225307424794550481786715029645609545520,3451291176753001137959005175626983657498022646578903150952932829441845,3451269778765562402580195121245110432217654738092250085314415211523916,421299388490755034036935864401125257645739732393793129301066854222,421297581028767169631847002545159589164349169412129963432274702160,8544966770597314454087117856402498562394004991245285830648746184206398287842323696238390682791770,6277823156352610373869534341773194197932412630226546143141,19473024829858690956220919394021286,6277787238488371329599417298349865449868481449712745328559,51428000964389639472092409565786661709637805227723695370678196,93547211611202901652201208337181079555928025870261,6277679482703178722444376175319648448787920433598528696248,6277862067372202671828828596678180434480640518698453381051,28272788618439287046031211340313546523452205272436319409718532025369964508,233349987411633346844766173,93546230378414166304782988020903464636212533669856,28272950384701107311899271502837930307262611373610644854241222356180021220,231610684240875634083477907102442053305328194785056607147401092485783353241598,231612340970125471674225616170236482906046406868277113366590933848533576855551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 993671323597889349151400537669547257776326823777861696930412056825053304278798348375135577471856896805803651635389958487224299334763724149593439720028089915545939997109519997654927628029525377905526972671472363367689509719362559416433491965479221381843642064129418251540434999541172032900217434013695198703133966248149612640496657858822756092485134680933132435071709190777897327027450445949877381113040150255012217614664667501687035305709346881597383602409675865331760651356340677136442700861633843453231575179530600151287518425848011773048935243633650104849200024129296944071908347835414791776272764724406734279159100036671351574865676340886415214673016860648916949194243276837319832719848755980334462576622790796432544178941761034189693402206292523328584867365043741642724977121890570286255461736055616174264961243016683780152370887143725389745584010199828085008133449997360408778674850321847646868521201924339384710838996176570830647396554997577854515204451072808899830619287436149374944844063723703090768135704900482646704086195615634004045021283370972134924715073211507731384748617910478552554516282329555012565227073048213387237036527745846232521397747757586889613985431436051582331361614320933425859654123620593192456961227025728497508085566213463302892934454519623377277463951226910122199097793973804873955709516495212592143186797452249388095682345312438483461192762340010061186722950392655213615090880178714332502249182117162792470031052179769561542644947435581397743790544513606550907319647145904526489566211508704989208847178697111262564079332330917629142936148696478749943907671073275416910242115128236313352974111588017039830186081900911450037075151132963119616148665607240719690081837810708019139917129377717266166658947238191066766895435380153469273086333357814770245082227054263714745112761562174137039313355219350421794513943983823732180335347341411041415040389166309666307730660350987547048992263534475044214220893187009417192558144501793896556250977892985235547980778532839673015430590005886768693900167121751498291800137172756077263203351666521887898925176985711108848449416458861015933208576841621743643344035745975958445759352701208502349059121695253676503142819257257972935725404101675197241707168056849601211516545154682044313632406955914660554324939012477000997371696246920330228020415432138266960463571212383338010286105379856799614343368731123818264919365566447853037973823108407553440218646992453103978761754320464602434604647401803139173524301504218831833291731460548583717500222156318500695384072862321678578971641939118241789988304469243110341864344431066612037802204855712432350391374141877643977434054424229427061499735762524228318189524353185881005437463467466710759904234652761875222550493089154134198811111400342398231916475435873179916046080899882251452793825012396346640311188614032641821543748702162407069627160281017655614773271816819486473263854842878596775759661139465175128073353255017353698649332)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766318296273044085708671275130805911311975905404268646,766335469140290175803266340408527440505652841425088878,766318296228415371392135803202909367714780184130761071,766325604004238192208568465540742309306232576897593712,421299188236497716913202303815518185944088801455781027485394022769,34015257187777239829315359021378252721584428042376200992646312441601110415,6277679482703267936321517685695022394685701432267347276240,51427240738838276398346048326909524595789837742893071485317624,127328348633584031860286114436310700013740013643856650621423880959985523987134013059510783]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 578388112416853719211593357468563305962851987415811411818861127334490208874314418781266051595179590831831673079495975195815552721092245983263165185988172804955057517722501155574722228619506241597675810275779582352218656062302995629559613413500537199452761350316324330850697188224723907626274891501570693910564631050405536038600135348928619086144002501302101511217031931115670306830147175047339848561044132303396080331392766172327965737041723184204162221908469754745736858651700415971898963762349701642950910050293102451549224867454595144515699358343159579128530850326142883008516866415954886164426651416325220950500673700544279359794260933591508081984076112679390496787178784525830094880021770392429246880062774121864237141044725427105193865761032381678515708109368281318722748476994237795220408926439018501919892965437297719475499651219720763074166117184707211870827458405149831928631438724687521313302216170290349158850806196095933325534620209617178962180353676745894083622052734288832642096700347351607944254370317918869515790095739887632468266149363747331286294506483255584079716613525148909545581540152489188408917737049485278839947172007235731636706034409728759915869529858118926514498440053134453185349591304696589798984401191083562476974836524761718346908949158784746660868176687103911772262312781085379319406821420168664799602797662643975856885252126174610546594574573820536427859050353911817191491013283086813806941195943698374948936208002851391175023748021259816834670285713041779695795524442223413110241198501152312069008868303189226288323549523537613054674962225927803995427824322767396908117442363792524164075517025973931163592340976073238161309153169265405977308329073028705379635642087783643551254528186204355115955471015405034023201412649473636986328594438765805663729162090195103371014851553687685420305578007996018291753798608730384444033965361405856415475410693290004906534631980516813494550738580117347237822699753529697902986082197838933080332787276419333666631868649069828476237084309821134887083720812377486274262897219102016477319268315222955119597830193142732523492673926132717378187863260060478197498981530159594300572663570311065653834685212365954036862158828065597473320386976198540644224910280279139054358718217281895702122036400673218562866054680736414853918211314746241700464840666880011842567094967935017643344479975763315057291077695847483739708771974281345397745269204805582959629341518126498588309420783804233888211116370989572219026583414606810267493583034434434420042367910356400197564093511631880093699471275706677679296727524404929984352754919676945965213106894028174324892298985160122673887358451620888650226304551271885001259587296445255648912049817536701835495099942138167126518444570393880710497341520426719401424069249705044430655235566674641960)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277727379401015637745381697210465411149095352347596829260,304684285785520988621419085,275657520292919820109492814,421296978868443102110614916256391626645943029836876961727049511503,51427853865776745194057146008203663286825155411319238547616336,766334374619748502350739321619107639638647663198876242,766318296228415371392784969070497711705046438261437012,6277799224263923561094157544855629590290801871524529058389,6277817186120473605583728228023281959378562938071864980056,51427706617482699494743621726483203676243374327742763533480538,766318296362247066502793708264946566183640718319694427,766334007638652844900348136722482256628286148872385116,766329988509166521794167639327791533177749942096507485,51427804697197680510058237718954386743797205511277088433648222,421299389250971597529200337887866449571080448334651428338276905568,3451241807397774878491823947515100536832461957938397346509330146800225,51427804804954196498101876179466866220929370615334436118868580,6277796231108570307404981063709092187343177616174681043558,6277775265867002943557027178880702101051341921644812055143,51427044579409411029184491978828930108473096509952386890347114,766334374129132107983065612505321837640383710067307116,6277775265867002943557027178880702099870750300927400751726,421292960738577997345038249172988466368650776959886683627167560304,28272950364954850923096726249785622302083954134360007011890946116171477617,51427535058799509573144152359564884742441882061358810403320438,766318296273044085708671275130805911690278274103390840,51427534977982122604405362732477471363831511692459122248528505,1897361962417258461640093177717305705613198551103712172201792137765525340239246057,93547434618654886958432623694363824082528897479603,421296576569856937592247786516222200645993826591754186582880826298,766318296228415371392135832919515235062086686068847547,51427755765107485568635096261256203054365432685686634677941199,6277808190575888734137968471561952684261341416673957524433,51427804813944258444733592755067282539711154915259510833951699,6277772272711605061153534162272116138783002481942934729684,13827855947949650220177840405203147260594795478,3451248387206317217921449805384251030240462551447946162216217957774297,1911606726310358863198767035354,10385792145794495298304341807739871,120973865431409699496455480876645266408,51427534977982488113630057015252722297203574391967199536755689,3070237586602510439711037305835,31436620939409270354924,93544713895070235765691103603469583751326211650541,6277772283674250161570828253508768814039062851118217704430,51427510458053468660969755181377037453289775028002076801512431,6277772272711605061153534162272118557372205137016028279792,11419032457894315889360543394783245264638391281,93544713895070235765641571494198073383218463519730,766329624471916239843650567589611380499659653488456691,374785746981441208491029492,766331450010803852697085843012625135480974475693274101,766328161632103521288675321983153605465812927780369398,51428123564025600209120250237186193607535037734273758096929783,6277847108903212226203762623647442919926724717927684518904,6277787245796905410427413498671288290564224585783892653049,461828407236815551720829946,93544713895070235765701007123783686649540309824507,6277775265866958325733076505429372783372959611972304122876,34156845569443243731684073558127613,51428197016056142177605977455793337230205308601044493741208574,51427510458053468660969751857901399820690233392790338656416767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6222269728738616779658386688035867898466241335972050858476249805043297381942987011655642947268696724920413055285768646724230163619432999351033903270026493192021407595162990231249535509335299858582399629910836077601322437016503526695232839170862084978467254215407894132929807714812518902548971871118959074881764293455694823603484009545568098657097916637765556428724646337058725370058566928043670903572320794427459461708997544075002127903386740415487110787111956406463526763765358359956736218285211724696976657801411560286895324535537333026797662411371268064006979865786271421984562153981520962130093963080115594937926708933650792560082409308430487872430948138001783101551565035180172500065165106929838174018635594729181028967706105014821192670788425930423366214337821931771991787904724832003388068882561901572708883618030982979539503100393336453920789430969008279967593737754928288521026206364836272482320105104889477564521058453386871666617054244224197190780377519272956040966192703314272287577274090690122107887828706145371055634564319652774061864231603784008256432137183045835940511058457328858224276544125408846601096472186600545208792295356556236759039819621194704775046317658879165197191163038215537691539631239461110648232762049290450619276768102361189215614554358792689823231992673989523199979197144050663396915084229399220413856098973876617478481888335647224127415598322628796620598943029363166703331060292430074458312378774735680963092944946179349603593921599925062637293421979267261816433286640263439993742432418729169831894967328167116354146196534331910191961610398395596627523843784987555448684772812260207668684014268227758820942910132363050054876552452138319926295441211980443691778898291029590852656006044749403950791973029378776055578443428957684430836592378447383530961634605775485641482643167950259734843129660181615474198724996464699881773993372326164766753909339557492544784287027386960106630707610403518815178410271737225473686806751550419322458361861236765657024722670546119996023992460823657066236157753171926629137270970605565493441396514087702115042817264224075821528549171993756700233899874606812006765459035239444064570603404299879083857619803865364514565105200082870271516625705491746810581284579978741328842341093006303388422268950520533743201347966291815295854707646136147540533433731547497945973451140092295865144633035644322128943869774700282609622554005748066733550061434558784579020656693308257134007107159804016479741690562527271762903272428657729462228868680889086702541149166626535407861430535397463531162502281903034812937025148620883552003650907005265149586216472520489461645403615578494743483393678750262692254171975828760264705744234568166534888849475597469244142798740048833705678931058241287660707599608589301906270958471948137761964974042036639271418354177188026350323948776114032924012572754072214638893353283974342256496920208101155552203445043716728629364323997747522882883361267454326572615132150484322955256382456393100370672679698798481568691457690814927918734723509103098311004506675738389950076301712726756763370555499647190299878645276478610)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4305841511906653186,628634167647023012543292492065869063536834970687293292336802837508,93547300814183695774693774480054188192359861597190,93544713916851630480939325505906573544608585102344,51428148134848491223177852195193325707582490498512792617104394,766329988509150184917323076589194057737413171174847500,421287938640317973252213382848580276414391484449683245513728996371,766318296228415371392135753646608591880995787830080532,766318296228415371392135753649035593249400794192950294,766318296228415371392135753649035593249405193850074135,766318296228415371392135753646607411253326476284245017,766318296228415371392135753649035593825945110990697498,766318296228415371392135753649035593861982704102683675,470665730144187232496415450540363252492133823045171442754915873820,766318296228415371392135753646607115943267521090073629,766318296228415371392135753646607115997334903726781470,766318296228415371392135753646613609359335244840875039,766318296228415371392135753646613609359335244841137184,766318296228415371392135753649035593825936314897675298,421287938640317973252213382848578734584770901918899231700587525157,2794063134611553568991397111472207207673418242630980638797965085733225179789800486,3855693661341181808610635370826655761819342524476430555399038939116583,628634167647023012543292492065869144686284052847573853608231711784,628634167647023012543292492065869144686284052847519810412703265834,7601944200991037152828793390419182586342051331635977958443,5149771107591444574796670545827964732281102633950215489973759501546540,421287938640317973252213382849909828720695678774010712697564967981,3855693661341181808610635370826657096158891766805224490818911775274030,76737569292849488835851134285384407170022471534710599609365552,3855693661341181808610635370826655764415560278386487397076624996873269,18335834982583794327210036293062699004894587132024523670060471616533025051668950594614,6277679482703178722444376093892899584916641736068696945719,3451190793341484836882132032311905837428249200105514807731873095922745,28272154979053443783738425608699143511909336110708187914477220253243159612,628634167647023012543292492065869144686284052847393725016299680830,76737569292849488835851134285384417075962408344417532925850687,34236113070874738860374437182665571168301495726164850737453755425736143939,421287938640317973252436455656048166334856635457619580502472963142,510157839519896177508134710921739664879114532748939561190447232071,6277679483068777150125435167001207697171080992532743992397,766334374619884619285597352371654225647286231380669537,4071373234678386926967971491522812811346595943500642389503189210149986,5783329848042452553929326949548560689324185319822725599482732994147447,345595288944403514867868870902108682789488187779081082930948570032347621897342,6277787250180652069860782858420453497221690862143651853449,1897351105804882657101387055667440784431623933179024108848235986247616418278683800,93544713895070235765641581166194944125009076303001,67236926099763944901485912468204850717068896056476,51427853829844631180249876236896703430272057291763145579574438,2208749812586886138876121199790,264782796933714012697179315,6277739348002719270572592869709760997984357481656318571700,421293362693768419977295130267112955592147549802116298238749717686,51426750325299422413827564888073834029271448523295604465874107,93544713895070235765701007123783542505764931646652,3451222059133400078624775548950136252998099234432947177780271472063682,3451190793341484836882132032306461319557791511064342200318996991751387,1146445737222262715880103822028268005509178877082678505,28272707727079949880610151092611298131137975883389372150216454644140750058,1241499629959584384347694349070351055598837,93544713895070235765701007123783542507963954902266,766329623133740852191593525667985878666660456214967558,766329623133740852191593525667983074761561252363122091,766329623133740852191593525667982927115551068648781255,2119690006893424046844519694781609563265225704890093276310176412822239053076805065,1897365580478335363222711241002566015655959562645758700737625999372426347491505635,3451190793341484836882132032306461319476691617066651812971409008506350,3712417667215713703170189566534536541035970148084261357132140528623763212570332861508275120782065965907059508256579532287]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 21449714488631722756151037433637549853279341565832037541469885740009856721838445304732522656804398197101269173975012440595420152831744873440766845852810748542505874702769236475392892871260001773687731364670257430857157253904235056070701356607728746159208180359720712288169433432319536746099972659013994246747687027809665762205623409426087475016711929889409997306646671895871660175328993537220884604611893144113801428681957100351640984640799512314866009352967941281947056931571465157089040034399207469726955668869594400105820499746586292997023777966912768488873413485485444877550920297766469061543104292525404652215979012563223141415558864082122894104011072894647596026397242512958944371916545754907979921781866746081243392496255640023477246314512074500275235165029066746891917204644262983403688825445052450457449176033555127168771527298274166980873079893066119865608540836518656224046726498467228232332729389873296193947373816129358288296715757083814878581556818928322234984071149863396978099561858570674938499224281047666103320263610750107459714378132932987041006852502688186770843645815159041131105218146557169907949695187063850816181389794425029488823646146913589714890375774306859016099673271875553460290995037323657070762935297578537051156263923981360808958541345305880794624765953922716397790420942927260446392663450803216403018978166810640954214971476061900305350217663920358146490021765424373504379439085653043145052094725490105709963696609351721180891987240328304526539556216400078707171905104738589089631577681712919936390432856766331823526202474217734765739668480221445863090959635117634792542361526893957077244377964331200522095819236369929266953831815396779610553310651166280386693988859937199341234673808897781686057532243738219917645774122802182100901188806458829742638227459373945824336786482410905530681297911910890935619817365003503847150409060735467887368741339628376134730881628221834913184835895880872878188069888314649789755296772018691513241088314797109341627149591123495319689151193332808575168343827891984856473529697543248132301050314598970726366949123352321067095603282623444354147223687298090183945902756672969517254046126486813133542372225012535582616084619846883701926778012531902621633566818949222497614783965418177815256960620099504657563053876723301404741530099704329400387560994813070105555692098003081367903909611228575227918062624517989009443791645853102595282325450324520799236748188487571584785051659038070481400479206665388508375692217515623617324840671222546167893904368466650611345038250100697834805910871866669898075974851490850680874181386565294472649214285378641654623925090280373562863130486914999076623201121063941653813596873965051090506372694311361625389963263923121577022314330328900928896026488209260081152431028117144518629517902766539401971369667676803725742226376771737075380879876905008171394628132504919114110892687779258892261078919630371135421363264028951125602918465287952458686600426797384335606749749294613546117292512583903865575861946294484439678402143067561380962973475450106512471192288605008134632891872486891815978300904881123913049414562520542532080631524789600802115267914790918322701988630017235204600418535010595816144566263118424330830)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766329988509150184917323145928345138459558177551038003,11419032457894315889360543394783377208450103080,766329623133740852191593525667983074761559053339866943,188998372617289801216624432668221729377627655534659313513800587809023366890279679741540195,93544713895070235765641578748342926564794725447526,766329623133740852191593525667987059258298765812316084,1254941487888672055143931173287121349121201192162968344404925647553680476430698937716709078967,51427535037847422100368328124196858986666763449532827513010105,1897361961975546697091604254409284494158839151282862584137618239362659387836872663,766329623133740852191593525667982927115419124836874226,3833342413710096795993039532165490742836414224680635840561602821502957940357779424306224680370921454166125587944105588735]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 16263762684508884438213357202669265674809534834296201411814578210937161347206116735840082842031233883207007572703306726771028472667261891539832638090137532688130587310722390366248335964005649736281758904415744160572428496076602086615745133929552705173839298180076235094551089615955922945735619914233145461612634751499951727235565946998648645469462007925620363042051048467652851001265367026905231352734585812705237533218383836339566543048783755494778589396215026981089463359413243018219627090437792323284355731731261610448231895788625096333509767387849587503547714525416821229188061815844132569561467375495022834125757609087118213811262283596650241310888692169220117797172512744539926309404906502177156488036158336668737625708086788916119198747983371707451945501340537685677631760405425366807177248244837706999549611530724081922203571700126934928368273752616031239236560043117900676322900110851253819852881356371427777694155380190254382490813339470226187566849940912020157742747356611173256826261889828153405442545877986492770010115379879146782350255174305764186380087596578678575733225712128976629421276597229342852109639932428996807199648928402536110165076185533186975379433736581366253362594010938751468374607468916094847694452965372527595224622362840332130218756454499349026146196205020278979548949573072324800104832117222860127163595405994471633562289842276375913197503802564877006955253103087932027810530446326832087000637525053684500187161102469992255901034345102069331975384289865028920216812142587698993074440034228593436870746731145292684998015820030197045338917348157206091918089822779058977207897878815390820442964103644176614216254073789441461295253128494155300591743143000669749003768762587236846508374319936562179134777170110932768946402560318327928781557365157294874742543126367103682792445200128147923756279387778867606292966536341315618082759499151497583947251884134939493417981789074378428467940172643170465644628353263961463924259331380728617851227636178572669546482188627675251534716742325171642252178048403778574998068192877533065793131449577412962056377581011765482393645016457014076789975890944229286079745355728471740095680946329141660268817533899378885496438459238816921765724806716390163751385746951005648339607378724511511167823323992455275855325586647374746934428451284244187082926378780914118526071195231214710895022282859519888601087619524783435032766301986758441837660152405692726554867151482866291239825044462100993519393915029528452869625816540120581027297390711094724502146759901097498904477978181638847128634945909571544767238028897104589696503215106344803071547004730705926973900256703643913064534965147446375525732429639927855576994774801579362884404528263815905789728295400105933900106976190654395188189)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393924860582802232587956957371001619232944]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 177 s20 14336 (Replay.Compact.unpack 177 14336 250646719396634356956940060498723253635611037296083997402939665198269701012554852394668281460955277284678845448547358106140680878007199812801835970840678559105170030658195062666767669069919287224720654913705534903276495458648666890577857760507746451150979002065322373812062679914451208954151416043247778303909629164592929968840879628789110154637247066438880630085591550779991059126542168753720370872448083900136614608057724747730704122381950374934944212783486981267353317799964064316485508527937235265417296973205053494401477136648074090600331927798801507898610066541432824097650240192861341773550210685641332326274113401932400805285393360717750683466745353292269751817693802188890662466915350248602790382386817033666966779680272620287755685309404260482841136383147974076637294475229587604254481876778210112616597747183900834669114223318065984661260908209296335899607978851622039128446803417295697435405103425390283644478680277188920)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329011134867958617234415947594100255842959492106483138560 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14512
  rw [show get s21 14512 = 115792089237316195436329011134867958617234415947594100255842959492106483138560 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436329011134867958617234415947594100255842959492106483138560 : Nat).testBit i → i=44 ∨ i=53 ∨ i=125 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329011134867958617234415947594100255842959492106483138560 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329011134867958617234415947594100255842959492106483138560 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329011134867958617234415947594100255842959492106483138560 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=125 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
