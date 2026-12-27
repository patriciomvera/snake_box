import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 44531361882121))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 114909770817673)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 99516339626131)) (.fork (leaf 117110136283283) (.fork (leaf 99516339626117) (leaf 117108525670533)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 48930482233367) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 1269787)) (.fork (leaf 85232590957989897410068490) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120409073885339)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 1286173) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 121506572230805) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076303) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (leaf 106113677910173)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 23641983311875)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 96218610196643))) (.fork (.fork (leaf 127005338427555) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241161)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 102816082665643) (leaf 102815948431523))))) (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 33538393350181) (leaf 59926672416805)))) (.fork (.fork (.fork (leaf 59927477755949) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 130304007577771)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304007577765)) (.fork (leaf 130304812916909) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 131403519221931) (leaf 131403519221903)))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941189333009) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751783081) (leaf 132503030849705))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225610002451)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))))) (.fork (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 66524279021593))) (.fork (.fork (leaf 106115288703145) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570745373) (leaf 106115557187765))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 69823216672815) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 106115288670369)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928820162635) (leaf 59928551710789)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 53331750395921))) (.fork (.fork (leaf 53331750363153) (leaf 123709085556937)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 8043744303020015894674) (leaf 1744981)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 119311307530389) (leaf 121510330785941)))) (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622493385) (leaf 9150593986187843240088)))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 9224371956933029675162)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 1843297))) (.fork (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 59930162520133) (leaf 59930430971973)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 128108474425541)) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808365639))) (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 66527500754985) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 59930565173323)) (.fork (leaf 131407546245323) (leaf 130307900334283)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68726792429645)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 132507192107185)) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 132507191877809) (leaf 132506789224625)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 70926621024345))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889558125) (leaf 70926889492573))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106302)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808609)) (.fork (leaf 70926889590881) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3375377))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3277079)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3195163))))) (.fork (.fork (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359011) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (.fork (leaf 3522871) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3211591)))))) (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (leaf 3457353))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3342675)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3473749) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3490135)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3375457) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3359079) (leaf 3424615)) (.fork (leaf 3457383) (leaf 3211631))) (.fork (.fork (leaf 3285391) (leaf 3482023)) (.fork (leaf 3391859) (leaf 3252619))))) (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823)))) (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063)))))) (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10469212171)))) (.fork (.fork (.fork (leaf 10470121500) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 1695755))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201194520)))))) (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 92369446043676) (leaf 94568469331996)) (.fork (leaf 95667980976156) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 131951865233436)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (.fork (leaf 11543371820) (leaf 13892943916)))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)),(m.upC 26 0 [24, 30, 10] (by decide))⟩,⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 57, 53] (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 40 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 3 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 50 2 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,81366276542479,151735020720144,327691245096977,362875617185810,327692318838803,362878838411284,433247582588949,433251877556246,332092513292313,340888606314522,464033908625435,340889143185436,464034445496349,393666775060510,464035519238175,94567933251616,367281180872737,376077273894946,376077810765859,393669996810276,393671070552101,499224186818598,19596021799,27651706920,23354118185,27649085482,55572729900,57720213549,62015180846,53959954479,57720410160,62015377457,62015639602,57718050867,62013018164,178140481753142,230917039886391,160547220000824,230919187501113,178140479787066,230921334984763,459649822396476,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,398961164933269543421546566,58794086472,63089053769,55033827402,63089119307,63089512524,63086891085,34536232497912903700559,178141555494992,239715280654417,239714206650450,239718501879891,459650896138324,486040249208917,521224621297750,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,408630210234900743977504877,32174977212080062009454,195736424386671,208930563919984,490440443531377,477245765030002,490439906529395,472846644777076,490439904563317,543216462696566,208932176760951,204533591281784,208931637792889,486042933760122,486042931925115,244119770468476,244119233466493,244119231500414,525629111111807,512434432610432,525628574109825,543222907768962,525628572143747,543220758188164,244120844341381,239722260697222,525630184984711,521231601340552,521231599505545,552019000922250,525629646016651,552017925083276,31947657357,33021399182,31410196623,31409672336,31408623761,33021464722,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,274909317206192,274909316681905,257312835670194,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,279308438048953,266113761120442,266113760596155,266113759547580,279307900129469,279307899080894,261711418069183,261707123101888,560817241297089,560817240772802,279309511921859,274910928015556,274910927491269,279308974526662,279308974002375,560818852565192,556420268658889,556420268134602,556420267086027,560818315169996,560818314645709,560818313597134,552017925607631,552013630640336,218839483159155665702949075,4107749085576597717,3723878398533908715133967536346,290175846595386509626740956,33946116849130403926239,374784418815867902207693026,295012731564574974149791972,2525699939344351588941450088678,218841106616742743149580521,2476109802223759500190707257578,166168915966501173129046270435636941040,311907879299243541086212338,23909610725211147210995,2416152821,4026765559,6174249208,10469216505,36780085499,38390698237,40538181887,44833149185,3490025731,4026896645,7248122119,11543089417,37853958411,38390829325,41612054799,45907022097,129757137703186,120959970414867,120959969890580,411265941475605,398071264547094,398071264022807,411265404080408,411265403556121,391706724319651455163306266,31289353326164871090459,33650536567599693697308,394124871286943072905269533,33945864629959086248222,191337842970911,200133935993120,186939257491745,472847183614242,481643276636451,468448598135076,481643813507365,472846644646182,222127925072167,508035851194664,516831944216873,503637265715498,516832481087787,516831405248812,2525699939344351588937154498861,2525699939344351588937154597166,229719520423821942130184496,37635807919851809476914,257527913381994995692802356,276870726549865660946780470,2416740668871139603660973150519,110876397880,114094936377,4209126706414113260082641113402,461828554846805744978694460,461828554846755158853521726,473913975381508598435877183,2476177510334555939557612818752,494455678061052546466844994,2525699944067294602927847412036,2060145022143449308805405741381,2476152119350389026210031046983,2198811231504886504403895882056,116241895753,2337464144601039569515252420938,291385511383846930658562380,461828554846805749273661774,31288614639056880046416,3268312835528038054057002471762,291386101679666085457367380,102823137622,116242747736,102286266713,113023684954,110874038619,101210362204,113021522271,478750269027835068952154464,3723878398533872666537954611553,3070237586602510439716137668962,2535592580064181918814509732195,101211738469,37783490022612003590505,2535609512110016986025940717932,162185370026511246986551563982979010925,113022505326,27747218134252147839344,2535609513438380717716632736113,3783299521305122794240196153714,470287788290532664729211254,67797605706495997883648211980384342395,28484961770008722477437,2416744297419774144189433155966,105505788287,3723877189608053071708579172737,461828407236833154376339844,3763492480381354750471275680135,10304702164991478401066422056653192,111948763529,309522645611327497235796363,10304702166201142054406405964435855,37783526058004213338513,111950074258,3783299521305122734857978089875,3525801946881099906468214346132,284130628156466261864092053,2535534550886916610467797373335,114095002008,284125610047548079492993434,295012731672674566863458715,3723878399419406515654096589212,101211345310,2535609513438380752900200042912,34536232493505190302114,2535609513438380695726400180644,309522645611292299977789862,114094805415,101209903528,20771713137710892578834817741558189,302266581756288516842918318,309522645611314291016176047,3733781915305984538622387294640,2535609513438380717717438042545,309522645593277903078920627,36602664210315653419445,70456386216624323759461067773664432569,23041728506159402222755218484400570,111946928571,115170382268,461828554846790351815905726,30830520495764186554687255288385984,479958604479581744309408198,400169500385016218778800583,70457359891139638563532955323616924106,110873776587,115168022988,24015403004544226530929624579445199,30551285376235378446804,25475914766627096899847914417197525,3733752895034952956850417570262,3733752895034952956850416652759,22716853402797709424417319644860889,22717170333583424789525594194350554,25151445798269497118827035401425376,2416735828444972180940004954593,2535607095586705494845100036578,115168154083,253228318989209752806616308309103350250,1257898213499594034883698889197,2069079638104417353813170523974387872731638,195868859424670205243167223,20771237696194649897633517388960255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7406330520119976720044737046029731325832438310359267668208521551294607357243875076682111428649239617478806181404212397992504133118384330119031033098152429934649820780059390283977641835292818715354069355082053689313138269360603201289683470635179310568972588703764082386896256756187615078729055848750148721237751537374853265250102692424747093924682090026592309997127761234208667208701549582950314987254543916348614788242598609433897566382641529945288332212036401661792923708052765385673705928980025455951418847758322787220757615893745929550420293090132196183827104408917712606969355954914741065081665160945309886369129062674163668454490044648421157437505249294273255083165605855247161351305832778084513353178781016620057349974136933535668895352915846696493573466292307192555571986623535363629217343573221147231097286609880089394262002356243612044613288734088248868195155942323229737074669582546240851926545191665301891153545798152075667587160078377902630804796708858835471658413547785299477450638879277006174519939499385562840827331743003824086669778280841177297452007455381129997916012912176656863452882895708069340242570273397011952247692093500360088795611832524791677628935866903051237200784245806264240137754811762073079614231223259754715918983102857328588622630226720340705316676634512130672571920692090584017040420093451738389924762978971459535941810594108513157891314558301219204196654218492026364402742727052505083674522720257666340691880108088626838980287032748522496952374090872604247416695036509152772744553505147659710271809373822661340657450725841660189866229412113629892256320805639212281443699993492387027299339110389425805804503805821755602204879089038460398337194358277460400178726967644903925481611969688135961749895486915898809549278689463671038847750546254198558603838840929596128134397187781325436002318364577519272711819065728750856529982194341638715372506492232717576829738125164592965973346743080571141972190918795945915706075577987341046001575216546862831663645815708134769906709085279534837125805762746307104896453527594631123733690508658022933043796838364709662152422895922958765151485046394682060716313409488171060569446189397163490477490207802425629979770371769820797555474862532157484903524060651084943805775774043204998608703894249498895791315487587597120150343112773231019232351723007060687478395378215185434609944496418265653740582517986446423009443927556421134340309282438483744167996666578096950262358676867200638533785337875895912041484986898985064543612459036593077157261943711889255879963743804482226230598038721417835393642455184049282673488559334854839121210996301118468937267462601447872621091024818871395939969398487769529175480919189833410880910522526112166953600204942636346429144285498989017346466458674661261032993504467130348188381060204134455662429292328948316567491237396006399976575611374265436362304378360569066072690583709515684853700518555692125710115631310142835996919365575066387320864174278549491514174780594552289913747848558075771740606432187186419108205434642084519502391393432807038550484086640186213695458275321253938533448965012204836962274066259004095347849436227578761160327126041317893348992653506150059603906265354106060507967783592226266456653151102871109219844805184491650993322280289303466944547655570773172104670700044948188404576041641895408742812553857818669133578385339801329736629831209700688950824510235156444605775544636398110311791302822577979319945433968478606418576309057918035142309332893899739876271015986629594895917222206795921974094110176726122972562869110811035734518000201545578722025785051600515720434346668263662784866556576509632926254198053785000535584571991663764701686261221204533563088682386256590238995882635914055398553285593324409247274950982769640579363291036596629681479861334777849750405279677454315076761913431900271993129715426221485726153352942206829359108245805387126687617718972216640476919137855404743342652018159667468802680462694526042847576081074761903741395052509162634912059642120975946482404381272778705777142822518889607690151415192874521657050420199680834178188698163237796411928211866477645876287612919613454810166732066461098663794660638706995537353751516332192248781508094502518010349543528846612685911248395084375330788647893537122184463355517827953101489860965995700629785725864171798530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [83492639363,3723877189608053071699988222597,27585315141253940271372237661835911,101209379496,276871759909884336914338645,3723878398533908723922275439448,3723878398533908688737902826331,116242879324,25475914766626949163759140548285277,2535534551182082505856134976351,2416692306967892101700038824800,22717170333583424735482398665904993,3763492480676610742045980365666,102283252579,3773352469772257303688145933156,115169989477,30506011840789780536677421714019176,11419331919670378768420472344998364499259659117,3367345621852282965716307153774,3763492480381408725488492254064,2069166696128345225447508863902661367042930,3763604910925408868345191469939,111947453300,113021064053,374776154674522877107835767,3070166259093691429063660082040,257527470516024240295744377,2476177510334501825987165655930,114094019451,113020539772,302259497341767517918794621,461828554846790343225611134,30506011840789780320504639868670847,37339633152170875229057,24015571418791378817272311907095427,3723878399419406482655862363012,309522645737434884140307333,295005647150053973879329670,116241765255,23041728506159402222755220095013768,307104349844871064906371978,34831632655246777521036,111949288333,276877368242553078756578193,2416744296976998197031158059922,1246944813012393125806699218289617168831384,454574557099129818909021083,374784271350003903954097053,287123632921345234632269049637967238048,3733733552221550857218802979745,84416120145519756447639098199015986083,3466348180898822679940456747946,3723878399124258614864468775853,3783299521305122770042350179246,32470161148251430589360,454574999821002989960434610,299849025120701883803276211,250569863037254002317940862994978313145,84416120135592052156078966266611766202,302267467254038449236808637,35420667275173707649983,36601258895891119215553,23909718829193849738179,1377629193944245332557366817854199935112137,166172485690399667443894345174160053196,2270441056083287990353557031297974744519633,34684040540910610682835,33059484033738884518869,257528946796050265823351770,3773371812585659403318149387227,2476113429001218344082526770140,1361288325845743537990507529104133618471901,4540129834176254943,23909772878986988360672,32321614270791040504802,3763491271455481050852513190884,18580598798834651636898844389872617,270821817014423907131429867,256314707179050564649096172,304684727102000548824912878,37191554706249824998384,34240472037204135482354,3793203037191682791817545257973,3763492480676610709047746139126,37486702611429177889784,459410703171527897864082426,276870726549887653323346940,22717170333583424789525594193957885,10304702164986902995967419068748799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 89286178057144243879809194076947469409969855593924448149424582936326074401218562904031134995012643249662756871735615906891819157528142675073516590951727486539127376649481340948296983182728975010578413384345883336613723212241660580687614905068802208925123847642574691427058738272161471820496407972623571847867115203576410305824778029299375864462135126629207552664165535809598584696643537438554495195637729195350291308903653887597102041900055565532503455168281544271209704016182302807931120933396392213363472538374058728269558889578994301192553950965835987291011291954643489324479428661457335461355385029487204682204119091494597768568049543446691556030846555243228210694032600857289007225241170855419590445250690991992010028521767792804757237285974714922093133004682193540237291434821011643458903621167851868232998783547101099978166520572526790303291915333632786580937021596574278689185005884230251291525103541712292359286097913494057954891194174540959704176902614151001285264559825149957529636373125795167138499236551491816689258604059929317085933603789760745353933195481650165584368368928334497490321609614005213947231731602625074288252871425995666346581753426310576889674712219758726505777400653282234102428746462704442229083608382431711714190415657547456351376650572762488051087543281352190988688741339428252800402290381034561237235720813362329230647714531531733961076889737510298474972891804240466950155669474864898895077435452077096724830483712788001825222735066844600827616873124139577695476052931436987488708894502324385203395302451796726214939525798818491302200406615898223081880586017590565306230281958155583223024088300238555244491387876360826352074847427995056279732652945297304343742883525414226392290648069123039790281240487220147342642984542292502469131576145899634667979755152084128390053538630868268711858948109095030813331609127932882854024285557865439836022487420599225971378031521376315299902628307219296102139231670550757421176430829033557297858037013204868072940477678028665833497687719732395627985658395770025518223697996841263089200616637745556294423971691603509511026885224653748569944138833499069293018122198769799497646175839620755698478954202844833373212649970425534696252288826156115182030349425013958800811403103655865172776923128605317625737561292106003260870148367634926681645818884570565935344031379354566414985978164229955056523950259145048495475049224203391726672393585363738188567578163108966730006144950254943681943161154020702113342929330335462028837226073967543371935104418204066904213855939378231994501700186291126591769091533481875220983191622362306930636053909568067931342546077205447102206123515404106811150819062599796303188049963615098037906767448153744779751980047157880641623755336157878631568801851440148391594927020532181240796507243504183089923708931804687486552234310130546398920776910050280612959457475158803202235729064913684314787166417812374292151388536170450401506463132652130346366708444144526186926936022395769803917951327215203777341831224890094933802632830906437141359316987866373313499973022693659666032686454681451410365036756312516119544099504354)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [680637185043761743939122031412482794525696,30506011840789780536690616122512385,33060384698677232178179,3723878398533872701722326701060,276872497779647279658537991,1911609144309572045044376441864,51428246220555630557409712802197875653631539528171464049792011,51428099077038464606049796989034096924726331135172935639864332,6277865080625879626251706993676452973206075216611262567437,6277844121960177633255305472606768047943437048851235312654,51428099080029427483752925539899946272874183973483436735960079,51428246220550149435588007291512865627653919376599521523635216,51428099029137016353502740945489785735426067118563752578618385,51428099080029426814616230720606171238230865687617642281276436,3763492480381408751883483223062,30108185147923100734487,33945288098829181195288,33945288098829449794585,26861594246142497985562,34535439789602838221851,29517817271173190390812,31584104809011551474717,24795162540335207420958,29517529023204852634655,30108185121534821667872,31436639013189729227809,340930363831959589640279074,336094069753274360757031972,423142632894712303955416101,423138205676134613663028262,308303831273901288814711850,421298987663598076791595411829390702842885400157356638645341885494,1257898213499540007081870234679,1257898213499503969488221246520,3763491271455481050856539722809,3723878398533872686328894493754,35049271596843900279592537636475963,10385831787687244639828752843969602,493257378863210619048629316,493255017607924786206938181,4090272371908672979719595070535,4090296556919147956344774661193,4090296559280619463344416560203,4209138803052015969734732485711,115167761488,4248752881947676631531862561874,4129915477421837873158001595476,113023030357,4169524721794883800937960510551,105504412760,475112864947218479671546970,475123491568991181428036700,106579530845,484794307758040261008233567,484794898125908214825686113,6277844123421857698325868118735646828061930213810328278115,6277844123421857698325868118735646828061876159619683554404,6277844123421857698325868118735646828061876128833357976677,6277844123421857698325868118735646828652298081763071857766,6277844123421857698325868118735646828061876082638567347303,6277844123421857698325868118735646828061876146425544021096,6277844123421857698325868118735646828061876150823590532201,6277844123421857698325868118735646829832889702480483161194,6277844123421857698325868118735646828061876082638567216235,6277844123421857698325868118735646828061876133231404487788,6277844123421857698325868118735646828061876082645011240045,51428099059075512643259598129503106637072713314420000105927791,51428099059071858621557328489840119726562303335090517907838064,51428246220553802966597645355931070117644681877510901049562225,51428099059074051141622267226584902952239997031400343099642995,6277844125614823854399136907076085374601986509336129279092,51428197180696495258154177888826201307750806077854593127781493,51428099059071858264685511628682418831199958262334747189843062,30255578934535570723960,34682797512225863111801,766338392143564837609183926935417239460922121080509564,421299389569775583803593944462431449607437066481895548750137103490,423138205676125801732084867,295012731564541987458782340,272040779628483008852366469,51428098936341161162296809303938310555796325603753990536238217,24795342688717003560078,166173459780896683451945461498086233231,3723878398533530386369204688019,3070237586602510439716138194068,51428098993213305349585801166932351971679556772662363664651414,2060145022143449308805405611159,30506962616218127946426125511300249,3819512132756706459,2416735833167861145145346495644,2416739461273719756116578145438,2476144861072528324441068770464,51428099080030888985412034514301090019369146653329456524661922,37488252071820866032804,766338393972318508003738353705693032284128509033157797,28272896454929924018864133589368080361327467144312936080600112216733652134,3486308759976618438091416278183,51428099080030888985412034514301090019368556231407313136358569,249913038346299138246847887147439756460,167502525477800362327216208234809529519,421298987491928640641463105743824810343474814492500274156981163185,295011698492852656843920563,302259940045597691345867958,302267467019816075650634936,2179007819572222628763344966841,2069076315439828495588664596880706399769788,3723878398533872701730917553341,696978715322273227600782983254887592301759,30507259808873757314894949487711425,3451281305935908174343459581788819136306779175202313455755223975564483,2476164203885642158507327034564,2525624985795799388758018593991,2129510768264001333967905723595,51428098936341161162296807974710314770880452699946930255828172,308309292086678227889591501,2476109802223759500195002422478,3723878398533314149815147074768,2337456890013122228009368130770,2069142770024421090915986617416159221912788,3733781919438559667073521161429,264782796933714012697236695,303476393019605481078002904,2812787166336308824630218069209,308303831273901288814613722,34978161647371867460827,295012731564508993519981788,411048357058066173695497438,2198811229143595156785464644832,231611567650962607345723558510539409302918173682025762354621018616001948521698,2228558066273847025726294824163,3486308759976618446889656784100,2535592580064181918812093322470,27585226001110549700297291700278505,2535573237251068093545686013163,2069153403604909313644324564816465576989932,4288335526114975498046181872877,3763492480676610673863373526254,291384330143556117121471730,24015571418791378763220315990955252,2535534551182082510253644616949,24339961177118137820708011818652919,307092543226093552830649592,6277844124518697642727202089824201657621760447561422574842,27585225980556892053241344731944187,37783490024808610927869,309522350535433726526887166,421299791304286648185028999276847328054339305532129814337554191617,2030447759089666167742744630532,421298987393857905127132022070886802849878951893222301966697993477,295011108088942715088803078,696982703249649489134464017534816590238984,37045314008291889779978,460619481417218525201634573,295012731672674566862411022,2535592584787124932802786137359,2416724951802412882353000191248,309522645467177112707241233,3451281302319561902066020131211984062550061341910149632305347195278612,6277844108440083149694433755899280678341582045437547484439,36455018197933184128281,34831632655242214118683,6277844117575226668243012920742317334780871931643272336668,35126023839124121130271,32764840562511371801889,421300393906071203873617056709332787027721366334549014350764152098,309522645611320887280112931,2179001774795568621825156584740,20447154954256206821151155791467815,914746799889189085788320324952080806712618,34978918342278345528620,309522645467170511610942765,309522645467163914541176110,34481294777909059709349235788092720,35569087794527936714034,3783299521305176813237878625587,28042438110221288936757,421300393906071205335430904473015133955387699106649062686047573303,1361287663909043520254777381361671472125241,2535609511666448367955760551227,227305653569578170133058876,227305653569584767202825533,2476166622032429292946103637311,3451284599355601579519673252153905073483541023533211614875536909374787,6277844124518474618941663171387740056263160201070996329796,168822178809387606603971444087015478598,309522645467177111901934919,14929656121781454110424799922885962,33208084954392925541708,67797605706495997293460516603259196750,285334978570979689565918544,76513056081,421298987565524348487018738738690876261452142047853115444200969554,362693684952231313743910228,461828554846816746537981270,275668145689535280325760343,290175256083412164899935577,2535573237251068091346663150938,290175846667452899757823324,1611747450475625213286473300916752916551008,9367738265731277411833979673708073549715410738048250156386,290175255597023407560463715,309522350427382521721099620,28272977357811007133327513242600935933884511738618391275411660082327033191,36602375944750834128233,207960034388646567613797738,309522645232919560387007852,10304702164990592849198520632841586,421299992220602992512336150489909450047211658245647954987479438708,454574999820996384031806838,3892234614885201898028365321592,167500902667128020416826783050263827835,2535573237251068093545686472060,2535573237251032038360120006013,273244834714925284021343614,309522645611314290210870655,37634727000958949561729,421298986486506792241535396481654105870305897044135584112172733826,304682366206947704148235652,3763488853161210035830299432326,2535592580064145890017490769287,15416493386690639870343116580033931,5620305079047159135321445132250311042361595279,421298987369317015615680092481530281631344163919100384071187666325,51428246220555996155848275584716598051857524282617498523374998,74445774203715787254945616538280203671,51428270740486842307024050230163618974233140289278530570392989,28272990837787756040598455399395296049964065209911449563783528851510629791,696982703330798934589699265315005591983520,67798741600669224645452894423341995426,257528946742000473762338212,274454203490631046900323750,421298986756243968558571531531499521995476997613878228040009094569,309522350535433719547336107,24339485793635942417321298967958956,24339485792427016597706669793252781,308304569143664240955299248,10142413177601617588666006243120564,19473024793586783774683179274212789,51428099077038464606066130542646301970972573116329660514014646,299849025120701883803276729,2337456890013122232409830593979,3466348180898894686956422927805,577178715886279451109385750502753301632447,3773352469772257303688146195904,19797493857452180447155474391045572,276872497851704879334331845,4288330689821401220373610239430,32209664899880449969088414540305863,24339485793635942417332290862618057,308309291618259886177228237,164839931349708635882773346021011264982,309520579395774673063286231,696981374102783336583550101968689448752600,15543204035607418596647632705853010041944316830365746331578888357585885006731778168319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2159001742638503466175230945573020468527642597526561789772638314585048939121465226804591876702142426171254833904023351257625050436524745054630854055274546061037526032011313139180288328527933654875993401666633324278088985604604837362270645538867881182912749754005379063556746767556987833273949331964507331674542793015737547769676221514060178170085148951892850347116645046837951088078503825641727676543085863345471222391657708183065884333706993580613629818796869724950925860233732778503769280547658377800966836115590771290890203890998950360549525822170378731353797891906642049796375506542108169487502978203023129757560323422509650158784306454011829311351948253248529253750262133750244800383155720282156769178998648980763339876891376688214983474928826341322608817709829320995643088818446647278336155617299574723817730227286367014182347694164466758890841089663952045383129696264467414240788044151297170140761939361076370612801227951703727144155209916258139150815700082359289385652189858002103012346742830876066368253849865135147528838651011309321640472063662146935772640775304930043174252882663853974438680050559455817208653677503576544618040166961128685651258287917135352303369553246600443421199341759322801749381162408985940252842026788065678691480906915195580804323597969251425950897044984079490225397768759744053588732443088689350965786731055491211224804298307068129459965627236214846911045614900967082306743768348748324570975227567477950233328371898337387210449926822393879144916113413145483862331684973186299623176506761505487078270244061748101579158315942754249258130928825204023044250168253554822784186695139662853433365408583038378946068047991896665182090778487239505687666001467843845867217341356403156181760509754013117894021320579553293868191892972028561945822455625236120325411598452084037880789358805567772174744220410737963723069828463581568869234091347872264770620844985874882066039130088010093840375094587405143422698610879437146426442767429688650534765484972921164901022979338494952818691957070315849146718269566850284038753164458909396537585412735800960054750511734264101261298205131645023076665363944248712143388751245849177631391086677755672882318340327191830211459540056378527294336167492896155675063289976415488259143843072867578342539241721600856844655463856172637113837507262656239370569158985727504040058025065141775853936578362861640253131074551580037644955928456928199737691788456270115222991878468768425023416907174475831638842182288973880976200729009747102211095816460117894445499044104559101437261514437776346123386273337263055403553248932129404868792286949446033166798931812487759752797725596345331821489639586468354527040937113455968889144039196117767633839718506671245447478308417386552414201877688681447308246907050396890529565477248657326731565574008799586926295134903937050898801758948483919519478190465778894073854079266177723257012070536130026098638108317547645882618317742153485513534495730416088455142244990805989929280202980661761915744717965859819158597450313251719747938943642848324747715393467044181446648225595744254118462947122935239070390475411908338305731694116575143627247875115550238790530378639768979394237802628548112047391805252036651608413737331498264040540190050375383829784353171621673308808050871583799179920923463612285797420558660167580937583310647683853536486810888260808989234960572373878582874522257487399373921651887331645911485080572051454596230074761903977638365751702219446771227665089241128195769745034967603698437489959355632969085694113273046619608339200846368902571373878183887453696085828393040858246354022810012827123700935728286616370742371123206068451681763122527462849401662936249450266434172540897127303257251848854603187140682640277466930512509049562891070978767994890208160786411756745237559759667356204331434639331339585675435543724703483453553430475677770347795825510820086956214486713674)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522645521213711166445161,2535592586410672580881959720554,421299992220602992510507462160375565618528511734982623836426180205,766338392143564837609183897224856739477750888420578930,51428098936341161162296801328326907316976011039728257851954804,51428098936341161162296801328326917220496325286697664259167861,2535609513438380704522493204086,2535609513438380717724418381431,2535609513881012525482542339709,309518217924320449979258494,411063852395152285389952640,11151712112846314364934975364545932863846323843,3070244839271966386558696986244,23041778062448813709110373809428101,23041728506159402168703226862933639,2535592584787124941598610724489,302264220284781517201020554,2535609513438380704521687897739,421299992171530205014397152603597109706144134658621335442646505101,302267762492004611255801486,275659882034625200912078480,285334093019179959473772177,36159095574643086366357,295005647204103770776639126,166172485720110228386743467371007907481,421298987099522969346932213561911141958428612037611034513122236059,10304702164990297935546492332054175,284125314881608709078587040,24014927624686742370886763183380130,357850307612056555664676516,3723878398533872664338930374310,309522350427347330101253800,67797524626382444011397843746247808682,3367337155682124784364033808044,51428221700627707587745781496839461755328087745717976788866734,3070196483124643542324197758640,2416692306525116194132773705393,34978125583382422361778,307088411101201899805120179,3723878398533602450560311924404,33507511276721658901699567054591669,256315298033368850871621303,33060384775652712027836,2535609513438380711118757664445,27894846130005136512703,13630789516704225927292148277974721,27894846130026611873475,3451281305533952995899660119892027090318000705314210735386760343951045,3451281305533952995899661011938170579402783211343930491598279460755143,51428099059074416650776177458830462090662707298208775879235273,10385831803404314033131170755811039,1911609144309572031850236909281,85080734004727865674042408792043951842,299849023751484437014746851,411053226980487224038823654,76513318631,34156845574283226654767691946825462,85080734133492976262689068722957358841,2535534551182082523452885210874,276871759855834540557342459,2535609505025548419637296731900,33797912333214169732862,51428270740479167327005561845652254750648171020927424867833605,2535534551182010439466004027143,1017715208382050300251315152331098527013199878228743948,2060165573882382757501375616784,251485055405562098671294225,1043087760396294815445315738258039945995539909854834938685775222224000388249489483722136524695,15543218856994730208169890300081838863009625145996974560206062906746271386332446889983]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 105781163866132153592481935034406769135581993572385998813518123702228017363184862976417396078439605560561018351422670856948014951407155257474923172939372778655251051948679414741370900544228545075215990820936494862597436654388886680705684772553880406328010780812227279975100024837126106229166664860351009115680478321554669691333868020523832900489743531385420458097405660154237581664520974775663406494132029890489700452523902281333115033729832744487264345727210082370482955796564750835085802763336985676364395117103496812231596147683920242838646541328282963857803783754941291003007323740320935055354336014082263617881296770287864184371404904849683180874706641209915743526837661884379992063740619798909523655181699068196793462701785418808840424788732236976263524365858731426833523409422810743892880664988277813701663913790187768803746374188788453834408063720793440946191568093104516770034788068921695143414338021459270447508515739044730095702416630333137692494686398198309421725348980194524020311488443418144613685570859032063618832628846610482494302643166968665170956045000411164161299763452484218830870902716068225832329997633846512757910887631009974792244512648240564474588346313846299920918004380816885497630546968778676109347019762880035241375227430441491696315859785425928185770890663242918498073515926917598705011287788437632498328870564831280255929125707896109044522531021986676648388768493785520555832113424854019812167514377140712460714195943623940157726856930604419051425606992766204564255253779137928116709466726094132552226105988864417125070957570688648995540244803294728702110479652016584212361263095291612561187358934070543106460237804345824343556636785414380134202886850824685036109247062038910478870010205118903280669277404743255326507493540231460004708835325751479373691620824277649245150210057222847835368824836749215893694330446139168059100534329849332022418417467608808176056283282167201051215174971108823922689948764102567367704167554360485010366816035720132395544914949881132278887925278526590163407564975776743076096955687673836871942831169491737334652250945408515442908828200113109181689729107522208147548522341421212772135245115387560140064549934786423513932385658972468456771434917669420754168493283642308933402806741099592893757673590179028110918506115642307288349573387978153303230483265140027251025522306911842490794872309643605010779934619042980594139970837974873992234718973058374903789151386882231579905030318178979657756961636972982196991349747462485603580141631990548546435779445969098275864198191011373309987148955415362660816160818315504551805687838559058882542568309462810256168264970659945288212399857568239277871124180152719372789244988157391131654002704799195407982451360593629452437646040428652930026645029579181543581008641379402902929881424506807171359674592390247371046027232437922304484026466847661189364861043889585157233208323233349503373180121762037827786054666367599118934476594717832724196190291419831056877469616056443360166269763998288477304849869805672649271872601208202111376808551603452877606894)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51428197180698687242941338176168298505780408592340926806595591,51428098936341161162296807974710314776925967547980388849031185,421298986486506792241535450928826898652577526153667960347815188498,33797822254624552359956,295005647150023189973276705,273244834714931881091110946,37634727000954654070823,304676020346983128644851753,227305210955804590183979050,1911606725867474862646596966444,247857539806734889492551726,3882326258719940343936451811376,34480650980171004309643544846964786,307104350637504599325022261,307104349916928658944432182,2535592580064181925415606458424,3927605124642084921,6277844123057017577656639443695322877503267319985724954683,51652612997558112589884,51428099080030888494659523211769360060185031430260716727932989,37635411574486292731966,51428221700626245729296527417431287805923879100247555645511743,31436639006588096059458,37783489989615380240451,309522645467177113512548420,6277844125980243925104645035154292887447793814235558680647,51428098936341161162296801328326877599160775403150936842672200,308303831273890294772242505,276876482798848542256011338,454574999820961199659194443,264782501767774642820323404,766340221473949372727365606737198082469160530336258129,2535609509748077056287077996626,309522645611327484350404691,309522645611279105838258260,251485055405562098671163477,411053227052551430178740312,2931588307957733810748174932057,3367328694677325181649181907034,2486073775323033812326495164507,4209142428500966916159241984092,1881896165367509749794790807645,6277865080625567497486695625977702706573899352391680759902,421298987737041114712740411770542218307756078076379238428059605088,3367348035571725408464978876513,421298987491937621569782729479007213173584070325316122766965708898,51428099044096946354909406869008902914924147867182091478636643,10304702164988674459868046803376228,20608176124192823071773857920718949,9087618921352024811390322480584806,166172891338591740477356867314714220647,252582202588480234453816423091140696168,85080409565416877166995646704291879017,166172810535768285987940306368754325610,70456386216586847059251190246918002795,3451281304529494031780593427629921676439279658070563753831213234362476,225987908146235002309253588375153842285,124232813523199499542396869181042300533244967458926,305892915610443749014706287,37339633152170874706034,696982703574217560389443564147258583029877,2773168248785530329362929555574,6277859094315039276288543910525551924095017869166497208442,19797493857452180447151076344535166,28272896428599641439314337533988665360573464489764655057815965482467694719,226095842306254599969642624,766340221473726145500823497236043477070152213970262146,28272977357814221499814604300236454532741540984609050243540239681945573508,18256347677705395673207877080127623,2228561688032782552100571256968,421299992220602992510507473050076326744559485909286789417004669066,2535607094701207700931704887436,2535607095586705494857716996237,6277844108440083149694434810703427148146165172543829022863,31584104815608889841808,18012899311112706976300097765578898,281713808976379604833343636,229723652998932800272767125,461847149182795861154797719,696982703574088819461061451322750323267737,51428099044109370323154079861639897834902393966374193402189978,3070244840157428127491186432155,212794558696989149895104669,51428098936341161162296801328326927127644302508372081820539038,2476177510334213595615309437087,3451281305935908174343459581788819136306779178830419080172418587400353,3451281305533781269585520239822422373620114783434928422411618595084451,2337464144601003531920529037476,3070233967941727076852239112357,309522350085058365258307751,5709649635919088655512741982900857830319364265,295010370147117765495494826,2535534550739288608085522749611,51428098996206460702839490344224824612252880550264910300715181,37783489987422799665328,2505823989943959364494886541490,51428221700625149246120489128894643929912275173707674287839412,265992165457110434103040182,308309291618191715114621113,299849023337186274900973754,299844891104318197011880123,308308849382854663074551996,2812787166336308824630217808061,309522645611292308568742078,2387025266911683102404143880383,24339485790008722218605243905120448,2525681805457057358504417728707,295005647258153567937763524,309522645737434879845341381,51428221700626245238544016114899557846740354353282708531812551,249913038346299138246847882733287086280,32322569069099636365513,249913038346299138246847882733287086282,28272896441767896404507270325993580237172628623294160443679323555616233675,291385954105731089848113358,23041411559657060924858603296430287,2535592584787088904016773519568,28272896454934142231233308421116383308837613949442260172913126742412728529,227305653569578170133158098,421299992171521225183095895568878624800229461524967556813694933204,33945288098829181294805,25151445730569651220407800007071958,170161711517218064532367630895829620953,2535534550739288608089818241243,421298987491841828904993630922608826516863835329011609433464871137,2416716485631804297076852037885,2030448969196167534465169660159,2030447760270347919835995937027,421299992220602992510507473050076326744559483105309632619114895795,93547167009712504590964833622057730053860550351301,2535534551182082512453205137862,23042055352555132608752573768669639,309522645521213707139389896,3723878398533368230394339826121,3763488853161210035821708483018,309522350535444721643166155,309522350535468915193944524,309513494963272268764453328,28272896387460822155613452977234807545970484988969063982877097269869779422,3070273854377098878590574172639,421298987271162470289510187939902581526096773016569921950489876979,93547390316616960958446714067733740603942918396408,421298987369242184904927085764538931791667366602844437202784852478,10214971908197524536129708935776715856776337919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 202958970842033347983765630892396866739641139278406382990853228446739472709105055619654927035646105164817195235785360504357540941103843229656909235970361221862108634606430812131527824871029242443862061405475060625779851396823659851171557504242865419835005059728566317880021598936696154703551617227732599378094645391825597516770636425031754616209812044368908140945167974250331885424641136187579023249311053826167943980687398896521421632761492958529583957873745853220900433243234199638589162671987470279961627898564752790088225406586744939334687080968620710669825989276220938766792769114881060456260217330239461780911944330338749095430541655733937859891454917297854171753794643819109069529351461256764690465617369502866748470813228592840677536256746141382609435129049726132960658957882870023871769119479229509339867194482447281749413054252264754693439151424633311891619780590665534974041176847773332548715978740460486627069386895576039424636474865378415607291508950770493477771025380626077001366137804718732329755367862919078796513281291879626155849806295564877855469178082477057497479017987507546569279170702427753974844811010564595125430174548245760372209655540724783000688348007779755186937742942722062080047692858253958496072329770512642917368296805153457765857341059763287601641009526502364033024511397624866805319200940887078795650357905581585407476255823406484171515131937670169511987331319546883241155369133250977205525042522741704818048651728191488099427977320038704765922092250849040488285337330855690175884178523584123712860195514932552211330001144878013422271223176013028561952870876027633065581709182470889936525452111466593963123948455538214228316829523602018065624660483378037857879729702769339600790712000089319313210159661438419535516948778359984858151853623921816517119763980329347010150863335398089174044126214417079984172745979099790662742668261204899106023310239817807608777942744926513262599582825683527759982988861678904903116406961121831787103838750346471528801697642854449726874623416666456540932517118236843738318545947802666090489580305739062803497691146269933245661814942966489711895016146910707345178315002685071149250866843548258397588145647107923518787566252392085646742138201442813353304168403084639156921580242807119909245471442347914833221230137758334430538573137747779097238480802234816830161104089766337796198082808082859348005025653227223783203424063152663042026954664645491495006757903221481308705457663460427253435138711155199156126480706279107572574108665936577858320525777621281992305188334735914174019667301135589141270463699393223213324802810255003770774060726707910510438049575121544909368344771951791754089234538541705537110424821322308204547689904058369131932542444959412027097845826208472057086194338187247585050545802463359825095708394634891213467459038542023431741555477422107646256536005874250665576180802336616992872358514694454689344643964891267029001969706411710578651504739009471114782190139685090535094407318451613396217960130328057609391429946431012407708097446440396955624442795201154148780392972372275033031856461253940910072026656365787810355891264228477777382803936485284160125611617432239073235110564728516184334073758121251063669740351454778380426028513343437157704634534653064534686509101701384537518931174299610703486861044475355124165815598082876475948077178664598384723118335575824433827467898882549781367202849845505158392844061721505717853)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [81344895537,170161873905246702903356607178482752100,1257898213499792219662293146249,2535609505025620501427033479818,309522350283243142510418624,309522350427345129734838978,2535592584786602453677386996419,139590177919436654624849254991234444822585609558725,76740610311775209225770364081886170601430213737395414565132998,421298986486515773534516909159018336832374954821487105419444460231,421299992171542180558813442022108870699663411881684396153903651532,309522350283199155333405389,421299992220602992510507462160375565618528511735018652633445145296,51428099068055344078370104700008366540907808421304773650389713,28558900518836120726630940724337363,85080896392761338715454327031082392277,4090275999424091667344141687511,3070244840157428127488770415320,3451289535868709485995499804332727044642870614544136728856997717056219,3723878398533872686337485445855,45749042318667342387937,34683914569881133914850,3783299521305122741461758974692,2931723701008756825879321254629,295010370147117773816503015,2535573240645719407047151164136,3723878398533530359980925164265,2535609505025620477231066159850,2060180081140026275020795026155,28042221911050895465197,22717170368644487329777069427563246,28272896387460822155613452977234725862913462138112039318373599879998085871,78947109268331337369148582219772053837697416906721553035696880,81960118101316944135789761142911733717434074800584639817423601,79549711034928458722476818004399989813650770309910450564471538,80554047312590327644690544312113216440227147181024696086534899,78947109268331337369148582219772053837704944187241903251233524,82160985356849317920232506404454379042741822894287138706299637,646734719126170315728065185544372665167231922783936369609117965046,28272896387460822155613452977234725865572242648240365194186455673278175991,28272896387460822155613452977234802092810522692819854872277973113354984185,421298986486506792241535380143444625569829507911484005854309980922,28272896387460822155613452977234725865573216322755676898917090883767835387,231611567206079055098785406789507454142822710408206809510882040355873989270269,20642754341856923578138652010052308024851531968244561427619585880944456885762223446782,295009779797226828402891520,28558900526089675608294316799990530,231611567206079055098785406789507543345804832785099875841389017415903246228228,56377825827973983312645,249913038346299138246847887142071048966,3723877189607782855722345995015,183777976978065778931407624,290168910709783553533025034,3451281305533168253408049244583100259605772398483293041140970505640715,295005647258153567938288396,411048357058066157857315598,3367337155829698736953710189328,231611567206079055098785406789506874268987081835245449325812370021928724011795,309522350283159571036281622,421300393905909555944648387032606627547343706999353608263719164695,103082735364008959576736184105179431520834282625389796838603389208481926561997798897883026781238401829,231611567206079055098785406789506874290767812423442011418798945650170695064359,65288135892129920027041904434872171716258691459567813935635240,231611788803441317676538515179395798600725569914023710573445755509013347015471,31732093114755835894579,411052931922660649335397172,162184315222353895374032518914072779575,1897361958552199619369250052419640314190029811728438961583538335997204120197077816,2535592584787124941610959248185,229719520423795522978683706,3070215825937757376390993779516,20642754341856923578138652010052308024851531946465825330661821092912519089644537846591,85080734143412214383964900943617301313,309522645611279106643565378,304684728327017046973356867,304685909207077049893133124,6277865080625567377703314380161903552879342243435635252048,30587141479201287606885084151323474,257528946742000473761553235,162183179090462332622369281533826276187,766340952224544808958034927487568470468712503426390881,51428270740484649385425915203641459399483579990011978704460648,51428099047101795059464353510165236579503675003355692107799401,6277865080625567551931874333327856860566262588884918180733,6277865080625567611821570911413026430120193496876123396992,3451281305332815934339261789311407630625066354124551391395091981245317,37634835038960754891654,2535609505025404297851882609543,374784271350003903954623368,252580904543996712395385896879654738828,304676020545159097721559949,229723505226832825865706382,504140220032987095787772815,455783187248401928799525776,22716853391917377047885653850889105,22717170333583424789534391629159314,257527913670236370182445971,3451281297297537216794762519765344000881975635453583761745184697326496,309513495017328662728186794,421298987540881685481906627010972794188822105150287768833696177073,17282643431280419404746526927559603,28272896458225954814903836676869022269227954831931011593297410033738030004,51428098936341161162296809969444764189839244620528532378590133,3451281305533952909086097219374558509379581640624167219829390029069238,6277844108440083149694434810723241442919944759474015411128,233350430457776687796886457,2416744297419774144190507031482,231611567206079055098785406789506874268981763057141968378158174295243452783547,170160656485294253834191632525371382717,3451281306739426161495532322470101147874540843780477200771489761369082,57422857603256774118541556629614465880315385767052111936861290131665286685293676535834519799152451129427338927103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 418812411465143184399065125471966747879889800491802417429867779847003978677928828036735359167940080434007072605326207242209717947358783345346794890036957939595801750328115278117985828239183830267857762807272455775107517309460804905393954796192736175243626830005674099104289719929916381239863529383642557383780373676088117487375078589310923400880454331924281229334346846602832542459590828096333602697747309175792613572615731202378101668687130723460820887472399967815663698300709826828113668350604075007703719870124855704898962518565868030671598716757917206295229342588863734852304666315184220655910205871263084366905039759106408381431659937443193417010664641349912983281977433165610814015637773875978590913223091107734938316204100646700349085161761965326576099691496890489377502993643260975573214289298506542734288821927975979912716962057528367055003283062427874528532000844393671178062436428986534264924346355884847866205150949698265234121958908405609113229496353491978864522263425679266833650969617677122026411141490583066438479911196843470821785945618951071766426469573600407340682133450221895909588437228600967333030197428505563147647656621878356712732922852128083963959354371624436610134450280212850446475560147433196968226865527333428537214197724873160026713988175403821590062794086470476012146741563069659487211351774750595942597471095668285141453396610709352079891502166788761546236541671719254652601198748871249715351613298512039089754058359322639503505980947653705020549403062707513444923272163343773317255627708951033949682691832696605090113082037114674729360816832707689753807007665301677305680837195797616823053314607091209738313399929942870294269301372931885813375926381842439330019016636119483187514073568972601078955076183698789463238579214573558749954889937172689454516434114982602504866775210928042380356259868347739531214908280261343267441908846030315631082994740306743941866029751475621034985055570741698972734000013022496285508222907009649453499319949916363991222499260258038746282915988281063500777235556148835378734636560369348619335174839970246645789894918025662730614317003116450569159072712246012479431283877586974671650736313994454355240765015346719251288861485846487696793252985496354963977376014455909323448950955854300329079099199398065825253734864754240145456949912162266917022662742975639078413470299595939767683192576707215520349716101840093101929255314435831361563418678138724398966428419429584383533689377015238049536627515632456700610517110796870603304510406869308379109649034192673973017968909510327066678926419349276908249840738855399185019858693093266290764437964963539484923824432095265790931328799270856898211779086430100417216630789764976056750324053467665116572936066960051381943023676360130643800914048921208207992107776185416505638290464625374929824820509058065117693248431113449162314349399502474567449751903350227241456596400592083092446914616490283150910781755968511856874052498092808635550045437677282438011322562664158636109109507972755845551433698009711847305082157302845064708440505651436962302779934207511759798025759367345608910792284609702474042457237438460510652928021996057796645547021934120528352285288686829501980673444973948884755115091612569614740420247296756488573365725406251273689674882115388042138316)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1350402617231190600583404881035552682679341,28558900523671824005078462306884659,259945322245334287285591092,30992789678531565876379096182627381,4107749086650342457,252573441607734292372735902988023766077,3451281306940293524790999744386951640291596462811511202973386289159231,252573928583635186298450881912705522753,307100807313386578793241666,231611567206079055098785406789507275736858462409037013033750418988006849518661,257528356446190115055901773,473914123135642561435081815,10304702164988673883365509836872792,28272896453289642794929256126603610156966453484119521964416715142628875354,30830500685095894815801069962927199,307100217017585012958993505,2535592584787088897419703753826,140910500516138316243015288225541135459,33832267591039696055123716804779108,2535573237251068084749593451621,2535609512109836771668075191400,51428099023144859015954387378436840855604251958751743994207350,1897361958552199619369250052419645795088833190174889125952910216712340587665300653,421298987540881686212657445676424496768711447861873840642061999290,51428099065049033961511483690194815836933121048998531636632779,20771574454571847300544948117413247,2535609509748077058486101319040,256315297474860923352915329,303468127941406178757713282,51428099065049033872303055055050389921673065386468372773576075,28484637436072520850832,3451292827280294363057991571859408142561908117934499440192133520924055,766338394061461595113193115642253978429852036238122443,37635303532075701673422,421300393906053240920762361926443058017120795797167361119330475477,2535609512109836822241314643415,309522645521220304209157592,31436512846421143690713,309522349724713217242340828,309522350373231563583692253,309522350265145172526800351,34831578539479455079905,247857392611126455057882594,308310767249662008489844195,2535592584786602458078922710500,20771713123199060376950009720839653,3451281297297463642042657834135107677345034508400861190452624111050214,8276074915343749669611879468178919,10142413177598518121249085675249128,28272896387460822155613452977234725862913462138091485513404830324942478825,35049241881443711800614141754645994,84416120135587216452368126997285969387,85080896432375420562882314983457562092,84415795567515961472821514555293179373,85080896392761338567880387636350819822,696978715322154376892464543856469834505711,2519867473371206491472003419195838381761423863376520029141965981902322973290995184,17039816640556232254009918674562183241630752241,12583341719239374948332053723776786074320591140793190942097099194110538659606265601369103612976626,20771693258129106899542672659324404,37339687182169042689526,51428221700619301990702211810153258195968663613393721477537272,51428099056077240919145426751233770865142764956305000905809402,421298987491916662904303727599043138478469901404074066559222128124,3451281297297463642042657834135098371937599227683871513279649231969790,13872457459612087283829149166329224361743752703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 565387406494995121113488174346328954712769330493850447446228812289371091496901270859403793244295094087571634841737453900208924179777446728460790869504500383882301964627502193146039193360987487856637808858163625075367679535789412002619709212318483066870516726297341293338835164653694842189838583791788477117099339059351920543837309998064513033515325910707820102908004201699386767317289545072666719447888098343806144172769708941463422762603176872384684074148590932041949546752676631968186948018747382531178617894418062174756206624863501703988272066871179292817986126404105172665007144663499634104403925564381631922214629489028237657801902529054461169174700063521306768920819896018105657523416389915294544647304954745394193253678277734094637934429835519272603200476304858952817952027215191964278280297608802231113612744598357568814663959976712441923917354234914899329800770289610803365037899699184831480924865745736521519416909511816169980548932344747210697876071075581453723820068311747030480619990689840251372096756689315483295583478748504148713546948886284504011266853919608583840419440454901857353350729055974346896328588133893854613328341774916526483769566793159996141319675016882403325937263676866926825019083326092679008841849287012588981728082706095548558373106814459623779455175122803385301414364038420540752351236402277659443840013475371894041183696906607333764777182304904521477567168951350685056648294279690581626068677416379035877543089333865797194395887804677120907742769229277739861214810625276944923200812324966905296693739752801253968656468735061389856854466055968998407582859559228589064913410253142005667511718413760977043107103552852266928665588180587762990402011960049756937134541851810255551587064505136732088942784723290317976752089377376137330244107381822037338884118748150721572316853407797480469153927285270605551312124546781309932758079816856926594646219186810863927359910211243410415145225748811281655750483014236654726027483053377317448433304437884212125436254392996416615130485162081423322579422441462223918585594648478207493780765027316633662466184240020224015970519652495375953064458850987863653311453935474455985079737595648067606021686506461998624303216895020973858416592105274192833219842779337160611643243558489940996320894638960048030542675985929307295656315038057675187674699192904836073366799415321635689897467159121587021873761681544989917647003025711668332026782718494988421352046768655924194529210261014590618136849491081858478802228583874437897544725326953922873980986624550130054590978757384919279564402269288078118110797484201726523779168591529191091400118590746487691664062972765808891523412452034385487941964855986854440963933031322778002328357261937562935550054437391752451809621792376390549837764533001597906244476568579779164776831363027640086278641416163523198620254575658420287612872393291005597855123302306521036177525314024528580778317942848348180937206161214783730519857232690082173026219592849577665552908883230854519882016701198538889529773216445529773916438685014897724836142559795384689215470649463348509563658576388927065556320905088675532752195097216224)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1693415217237803623514300417198781477166592,671417287485988406360389723282732922613225988199608718919802265089,309522645611285702908026370,337597330832048561228486412655002665917957,31584104809011551575574,270825064271948609182178840,4468072241212071455,2476177510334555939558418128419,307103760846097399959526949,37488252021224001936936,36601366995456180854317,2179007819572727036320462282291,51428099059066742518322126212202447773187827843589580001091171,298632424608897865702055653,309522350535431527503634160,85080409377227024261376313574648880881,309522350427358332196888307,30586745294861335454268602926538484,421300393955114052143132854650101467247125861319715467589850996469,20446778557612594255219891671801659,11419331910365295970576761916755094000715407182,299846662856510779992317776,3451281306940146393248647458497788887429709405931464453067224471281492,6277865080625612153422271394574139929936736520555441397590,249913362983719222503246424401524432729,6277844124517983926324045307388410454370101967222432571227,307100955878227854523047773,154206675261193696308501428277889605470,299838989010817768354094944,304684285605361614123310945,299849023751484437014749027,3525793483662492838916586086247,295005647204103772118818664,299846662640329200445071210,1911601889721474546360600403820,307103759549111285078335344,299849024039802788860698483,1633520203991243121339380123845104565624699,2297839181240535336194228264834,295006385127916516320354179,2069085621009077348776968584234575009324945,295005499630151179220656020,147561671156641343425593460808686706583,307098446670588099741786009,30507259837899193362654200898232218,1383056425359871680457920214349379871252381,20771574454571847336573745136377758,15416493386689754300513593473179553,210376116743724018434482083,275658111003032741124415397,307090182313070274271420326,273244834823031467629715367,308304569143664237196779432,15254075620891415865506705872920490,2525695111463303382172450365355,1328590646377420485285854965280217814474671,147561914545556587245638548175702138801,257528946796050267701944243,2535534551182010465854283489205,2535609505025548430632144510902,2416744297419774144185135964088,1911609144309572045044108009401,188614861694848129923719100,421298986486509787223810401771360697419357863991047060124327452651,11330128952835665101802556698125895544821587949,2535592580064181918811824889838,766338393526243710348458160228470744907601062091530226,2535609509748077049690008297459,1911605516941763334408210259957,421300393906005338742829562639583270966839508866102584715710799868,307103759260823715799867390,170160737931852572938490288779079688191]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 599032995205103144409037777938278691793832021835612176509183395948537267251000620432528369085993397316920184579749955122846510799641074954927829551507809496853325431209722335056955060784126878698093936537109635676245063746140025871009632341879810571927812465154983325637763778580058433618776402995737655215867049346480725247440536804435266908231255477884549999702693998296260209154222154459914468621578834476840170412483565516375948759010759515075641602984033401467400945387248409685016236833608092363133931231475050547197084356552688672081342438214811223237699341471833320122955623787650934015217720612028468820052419691379178548930662116243447602474961010565116730923102917220741656596024255721199782003827157565451402162983247016101083804390805978158078130680709048652205032640153446145556462114969506213378775928144389730673882929522825275778263965247792665711038586872497387437033296863865968175176207162901857631020991063231509431644762819543947268897447207205561900495784690129451079214752579968093255393166951248987809878255718878131501303316690886646621285334521613604035547994848408407629222372848930723351942719473021984090517158242767932092366232705608915978569141080029755207631158968705503557032171435702989989557670648007316154750617383315981721015597100143666656770680101163376833044875630398215093969652923859783919227109788717567826531659214027590002985027141292842729870615095019107485252972213351396857053440365437046364408528482615694721305770380797203498341495561776876299945104034137519215701553668374664650905065961458597090831108101445532659417189641991370744801603439660844299970073218082618904223950888985181897154766947356470095300095070669075166543309150182030582831332564585650931023865601061765374348925726824972245747346819373623023468915780091972857736747404401808434046677051413876826060239740540224258160733905425590257218773035176619739392234533878388192484124616621024254399794392313573711361185443704515403577556357402629513209772423189961875703947097140910342990848552982562593780631520644464337632486302683247871947808153287536318584165748100705608045047689585821029952347163195692961575960852785509387956308241628177877042520307324973785500859335997406329920336321062444617399652331849833401282895280461036361880227876966662674665000176146599211239363496463153460823744583808425999053727736235850452730154462182639149411201057943201744077979608675843386894649194888225598642918440002045891245957642651385545426059367443029468216727143547973255171554960792564242740361879693492865509395661503995400428991451804670903446876948183502279049402562198179623644615349169223807367864597318080738222575757587332306127999088887616305296167064267376493038491164760905909717500196729856503757784063568890307492804172543169283414938131999187141211896848372643286628621576203640510500499701676340190049449280513343308282354444239495150669458120171414753302846184010662149681379565725473643114663221006187566121878496198345501666416253481884138279008897035370187713802285898242067729353262757809224454344223573475614729530286499185999876914015281949896938984118496803291964679814793468912091916)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309518217924197285618032644,51428099044096946354898517167923198921260985333433909919490054,305894243776030252389769224,6277859095045968778587988864072181936125268384003202457610,2535607087174017294367827959820,93547390316616960877287365092184209781556334272525,309522350157131355680284688,304685907909820435555655700,3109852876342722333381017640982,51428098936341161162296801328326877599161218088935913085739031,11419331910365295970576759850593568979985080346,20771713134078949923535315331522587,309522645377118313494061085,37783526007417282207775,2535573241531181121590555877408,28272990837788960925330681370819737458409366634643976864986216428587425825,231611567758808974626362014143490327232719171183680975028276912662614613139490,252573441607618231214372233678394138659,51428099088994276653714744516226120795098544141196602497540133,309522350535479910310223918,51428270755453349868592868579843883990001306045152799888220220,309522350427382513131167805,290168910637725959495098431,2387025266911773189790659452992,12549966921803110728294631509617886822529874851754988586230568111290970066922893126240921631006786,252573928345834637301749856926650245187,6277865080625611979193711441408187833241797270760834441284,51428270740485013645797989332067849028819652170679250214166600,3723878398533872699523302989897,51428098936341161162296811963367867698587770285907819343093841,421298987663577111549358900396916681894674108408666406550041763925,280462239018012621613616592770893261639675573073393958935239359406137324347484,309522350157098365767032925,309522350373271147880816735,3451292827280294348094408485294649326245710216890246970417510778380389,302259497341767516307955814,85080896392761338567880387637424726119,270830672082138219718516840,166173297392874088971662289904080101482,32912919032622482006123,30586903716127367748288533996118124,70000300929209472467080415326410166814092215923729409678330656654830406065563713620903637963084341374,10304702164989264179208858186850431,766340952447851734682455990118741146348610499538296964,93547390316616961120705990896947103995520928686217,167502525319324692124102191981284434060,1366734176108698603591385921946755317801105,34805882676760835217206694120431766,2456354751309061566943063711897,5709671415984738177134914958935709228513501343,2476164204180808097878546817184,1531978384009168790075028260451402200015853863739444191515767405716978778473659778803618226344,421299791304265691713185224825439893502140521712381095614141407402,19797969280834093634738913020616875,11348474214097598806947431799897513755655127687565208910448512142123842264143610567422673581908152,24015403025096113056336511836659897,421299389569784546825752995260214679660954670390138628064509927611,51428099080030888985412034514301090019370327244950173935968444,299844891680778949317238973,252571494337873805696006026174830354622,19797890041791246993900453969010879,22717170333585490824870647099400385,2971186667128732985183248457923,19472975300166533287449279930704070,5397422862939907787224068996826414734591533259,2535609513881066581883485036748,696982703249649497591336151901919766651085,2416686261453242204630790316238,15416493386690197022371360354738387,3723878399419406447471489753300,37634745028551598252246,227305653569562776970371287,51428098936341161162296809969363614744384747566726470773907683,10304702164989264791711600574505191,766340951823289303018977488869592669220478583346831633,6277865080624898355347358623736847503741231814067852386591,309518217960358054099689761,6277865080624898355347358461467656272405343133965514842402,1897361958552199619369250052419645064338014535358714512094113489765863365102444838,233348806928129804668903719,19960188946001376596152325422391595,3783299521305122770040470872364,18824057038719933631408865756586285,3451281307542331225265988813152096023343715102120430805071158631080242,3451289535869347114898940320595850696482331746564217140748176143556916,20771574454571847336582541229400377,1393946128717562140540503681389659046682938,20771574454571847300551545187180859,3451281306940269004862345890165217906739162057864573303147431351525692,3451281306940121840392726733808221955987836381359060107232755926671677,6277844120132363884507294978271307781013052285856356114919,51428221700623322547479787088491874457366051730574656815899112,315253330116478759492272014252372370957961729475140480577090377342174342661295966492047112991960832446591379721462271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4691299177839982778962508185939554976821301257358815554669250704416043165423001364307693360482313684088029685395734696658091499564773354950321677530239616682147796482089004613271991248294430429495236601168360071766110520684525521550757954030971151054875903782085992332187858576562876081504673939493855581485631445986398221028329115546610660320668897061200736152964174845238286561480762409236950959424183549846140058404072107668961320444281541456968717321730657765132224839841839798860930040830994323955315592918066416216048721094169659431822484656569012589158922773748620527976937773321697405683637044088132685837064563929320595846766340797888913624056839859790947592251451309733816580628835039023323769521335233371035644385158563153124051153506527493640355214837706405383673960757763462446718484731900910037059648524517138091058215157855356036975526142353525283348902529019842160843634892557150727287609395269462420355316976388405929291387057116906459565037842835117393655558500898776229694378776511722094379209969386757923725450739818853004260201948064207072164603951553850834328500814999838062137395560169628886268200015466144263725393892848688617091095639257563770084430320871088190852434647518650437530917082037588777113745241836697455895881687838317113612369444528578924876134418332406732628836660141588069394716026536117094891813106391745787153119789912936388189821073246786951116919441004960706979029899099032616611171322652600915369188730526851285748981942112467847907061338766529633890551074832662060986474539257271919886108389673354153026749086508149047655974707301201944989653697487566490422490588153052503917269719302396605013781248737633520136421360135037839122799936433570320028304984895221585852704103913236127194409327160434176061309319312193246504006182586153549020069373956087392880040001417246554286813338006386497016494719496894096048457556752271015849239990415594482313197512224397440926514934647899806014474007825239506035333148834034738225185064165168676414638676720630414677650909237393061815937140167773127318229586572608444068912719091458132507769976012520176277589249467674161739040102752104807961262334540789063797626475294837386792726618926986598530053416571048329620128281957112002670920920502252200034702638873938402575598943757434762520170944836268958772442284344414963403141242349057762749451154960823805127972697749988664283397075877357811837900462401114796070999076129276818067086684993292500028527910831236066770989074327852967229794246510314937593991245366082969712482010301484972629392348966479902978760680184246573614559239683656040653956219394706291818201085888948892624463812041540714174473773939815339229806115785843218689930773364656649570696875106936503452741352832834914010242362523749570816654232732627994384116740632403215107947476061391453773833411351355105585139117963891981993590068964298835936906676430152308812222263129677401725940950964047097192967576940644277206528417540036898770214972540957883810135327654703783739806019065132890738890726286708657525412089356258904241693219672781138006304892354038600991629388277681691918794016146106840514567143453609821414788779271207780118324866435808653)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428099080026502874677600146107993394136739441508576631956073,93547390316616960877267556841744380366990715101830,766338393570845200745519406527259250611944851328344712,257528799168006098885649033,93547479546856898610146634547215062965033134432906,27585225986601521151314490605478539,766338392143564837609183907128376610624553560030192275,295006385127916516319830676,6277844115747858972514586223660253283602793627349970985772,51428098996206460747468203995984009657884217749601412896400174,6277862087468117821295045644821719986817425132598544704466,9220259512241330936721424899243388425260887055022542955478,114018988987924019198598695240767538337725294581577000378004107151349564574386779512374746622000767961,293138083201026204738982271484700430823947167420277394731371629927905133443851432936670591110384821742037727240064442558854243327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1013986645304793045947046755318158930859471861808479296014191490260230620837254751177052462055154007469783377323569620129310845370858735806093286274669648064522779554778232535202959813753753596269667022656764254438277126190596422403198017586213295551458433621382618772106019991987787954667213461121020294973622098751857212200175598691661667434052100734857895522653616606683818335589862961399869602704501495158284214655795485703519791943818529986187657598771299157790798361115120332099996227476815355370983153882247508659933225033462629460863633733875604253748202384778797626613675087405857061626374202738293608017530395561544690066078600408035976392058226327048300268519089188233550410800953133831190493587527276549970461563573308000764364083303012538155532941843783997674880534155433763187044175070197978525958385547055393754812735930014966283879779108632739716129146474552680155589861357247364053126374281603368775087680143267035879597272688719549384490750483736920042968240702432140298188519082295162426057492517819476131853280754348677054190876208557412945220480561373469913623212325346667529523679452755757903474233115054533948106364707106796802113913618346212705828079464763083093582492749757219720787669244401028287792045248567741856263572500735282029160850486333683059158983916322236598128495519914086537969664190067290516196548475808799323840906343934126683589145698989648631899650682142905201247699693586100670548877154630022738827544658926959948131779173057700208746752169577113130448748531016344790509015331697397532695044169410412619064492191569398721902581135414027995164174489397711298080584793636970957441558401779370126323334717631119184074146244701029228633149082530751652641433598375559012255391922983098094013025429865759918295030803428086644003889544183616571859274868651854282362520049154575615280972345743984293897224876636023466917496918593935417139403092611044117350480438989408435550028749414358919219246182172835322724604689033443892280693353032404451239429342689623704389277180581146049883483877399931022691253608846471946579574307098564024665705328952964784752200414141350099578545912202883994517372284993562261398068486307499691730747986303864285079747859464107265292324266184598323599631350309891143997713033092224250891325513672557640339948155206415396879147764562381044364598502266970642803851165777706008952142975035504395679383811023373752390589578735450266046464928228228862901262422950307504325433330628735843450117902262874171522091714339108527084835065267403693451990959838974446397062374092283224538713724449439971627347937549972777448261203031224626497435896341114044020910474820304678674601257267035266925322567867135824329062457131559794791455968529142602911013558259767184667374702338610301067793711360676946727470045191640993141892320445)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16772011610451488073078474793501454906436494699,93547167009712504590964832413131910439231376729523,2535592580064181927608186348980,128620753207340805412839218417745091397708449588665,20284727257128865654763462301918652,10884043258167166261410153625189545310506034626,766340952224806149803919853687520715217195432882709957,84415795567515961472821444180106323398,167502525477800362327216089487285265864,2535592580064181927607917913545,28272950397858112435695213335690657320326512183764352242925735638009521611,680645160006108036966635900262053090829773,10705577370987669825876828002664136756001646032,22716853419723113620875498804749777,170161711735163211439940828128785540562,6277859094314860870324961417868827539534139788773560133085,28272950397867553343842767952171975514784114834581124722582287282616051199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 500970272691576328257702572862453124371462601002950098847657524967837023658475913168631605650087034002181863210830814081668328398006787915338919747111737265991240663534687967810569042197515487157808955995957557868866588392659718389981123018184176830351649851534133658898682944404963387923826099397668632707290937793280725457526661265609191528124948408386303761394887087751482125640512747066227425781369142918811279442746566410875847975520752308026658562029891647753354021530070744875094353429545852755291961952387895669499366240506174970171011080673204599505053932402150285263824440870839168979327476669372010330307048855640759899343261194730774296666057717759627400734124914509950714573106815465386009622014173391287743896781142117961390857435136864938461792035940697451748504209728068393719768489944319562953046595000633700192740353859076629572125378995978686184179583675430416381211828673791136048057889288453228332299365479933788723262159550108329430460959273455878686873642000032693824510364447280713582280619329686212036448899740858489789039346903378771709623228351222372003405089545580777285017827115812269884173200177556418336409968407230568148061884780290269584220501003461098982205857522829002729206303075430411163683729054939455968670901834953141154201886389289936468890075359711319994478887555138210602416573603357854567529070813162289708232710273638764800414938151443419531893875209326749642125988701686158047616368538074229063841116011947563748846286012823477367080825535987079907907400206530682309804542728991155757343920489109353697186085850076579712299739118373388171322075685983667464619143284116914161421318030723938398988145059148963660869581041341138578523179307691421269624193096202093198328534097120025915085635833170819864100396398443112635867990693183400782846278819346830354645488447011468400063850888595079792022190216318424206244214285708315822656233868508744154360801220382003143522359252536423809668881611552869930981139139089493501385577307306015449015680178319588744678662195277198376047469615719356663216820238269007989187625509869224627657158589382876649752985930650082047454189719982469295720839715614819334507889065875817266302917508860244971112330884768067605879550265595708439714109124222547337793360575641571562708209651577720234473235847581481981580058824415231216609603966129256862601396902430570570545359667587453593656718554829611782232523589334647959678213912288772295773608732174235201811640770251715504330100712162226427185131791686233543501416876300569800712872986911603635026260627669620556672985598034751466437397716860684631400000147942760612704510856573946899943006410900017633020322275620455192374672040236024875222984513378930993215766784545753314565629749486172173862900687536119817193538568710205121851521020077263584367376126319478620271348729679024)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93547167265608832605156018160364260416571265754642,307104351286267039396144659,2693854246192123169167184012823,4199238910695999567118928193048,196746352562501594857970170831886394906,2535607087174017287769415788367,11419331910365295970576759850593568979447850949,11419331910365295970576759850593568979446638534,51428098936341161162296799334322624619567358596656433351862256,30587072111031706632522792811767794,10142403245061327295815636929521657,421297581200373743672572948570593015704595203375311366991861557247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 684121304362546094713535903499444749438692816848384008169018595705738943823269550839539555712140377260195759787394433785996736185560349673403528862096947380801619393299739383572615327285137843842079693615009424789145390024500146118823566700750183939077146157072510886244318071529621029899764173918575410813603774122784871995783183433749335523984901389925220595904265466402195976906001663282916753746242457330783791681039914419192644747974638966841438901708064182305519282558632632962901903193205135835207008819843614591761257260632598550734109327323283483610857257792478124068463247524863618843026096345114734932346448900301249789243705492728745722479546544894186865370577454756159546687871161130728167461752582532542173214818913196316728654215887541214314418730199099463511372071453202562242687287123430973376534059584506343893577727234293413838109906161154590016903351902661374276460587379144928189366642895441295415247739867756549047504631195235642923267612539548790021496203815672167078385108276314342116266844653283901848803493050487127315158118547138185035092570655430685499761643549429707693363972256923161198440800364453554470149044446130300883693948221764782886531775164485565792292110319813525367216189021510510677551540234112449090152330593192159914058087633057888485842770955454259656920939167760392889682785591087284879425494039362860544325331473472888092766595503071920722407687684555929244597605296404624022961668812666557984627288153655616213717727487512542352389648356677171474834422130319460222018693545416141956178023441634937336046841963285552023688818215886593255447694853559554377348941778179495600852429434317154715731898516568550115623328691387640610643662185065643621281672240253820694171346077639172383804346287329572273231911295894396914252458346303479676169317637462634782406404562232918381646082573859928589596285425563317766829070022042392038945767463276596253272868577110240700480200746732306474068264049806993834863771780024595441834646650354315349260947913663159263734062018440441672867005232249472078802319026723074338971423446118186968902198816762739492256414342772442972803926683245730425146884029876271235283584872303833391163440251562094944714384656141719832176204026032039169414712810728124157609740215703514797549084605906353356643815153638697797609068430058056025717476727777914793183201421806226497866437884808110670446274081897600342149385041689297258994122093214079783219988712877526309941989088993710149308767773241992212636169315281260327949813547656103899592484225368421117614953201129803773216478312512508441255537150418736329151238505346660952303981359442277411290639363192696256276601185054678605354518290412433875287099558068577604752147710930629105145973846735129240573324600807532155902844345317421906609404191373421679868934035751791032441702213051587987515431876928281059936160997748627525133067664100737810432584)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535609509748077056282514597925,309522350535433721157953612,2941491830782053207821417982242,309522645521213711971756323,11419331910365295970576759850593568985890662692,304684285785520988619188517,766338392143564837609183877425070256125114030952425766,766338392143564837609183837803734410715315759717165351,290168320431994189867559208,275659882268902548737272105,34535439787401395218730,766338392143564837609183837808571147353715975831038251,766338394284469047098499347062446864434765565393250604,6277844125980332997417010260006489058023725723681969023277,6277844125980333160752546382056951520443537290930710522158,93547167009713834224618723802684882299098448144687,766340221473987484352460751845104356985525636137625904,166172485690399667443894345171471870258,166172891338591740477356867312026036531,6277844124151493387167278003371059988976979522864406735156,167502525477800362327216208232658151733,9637098299356852706194895290499518290734547962246283274552,290175845820747581702449466,11151712112846314364934975364545932863573764413,51428197180698687242941338176168298490063930143347408236882238,766340221473726143506575825628226117114283414854707522,1633520203991203492749241836497716188195139,34978161645170424457540,34977837320018503051589,1383072381937947380777798065889466391537990,15416493386689754300491601089571143,15416493386690197022331776322152776,20284727257128865654763457466509641,167502525477800362327216087286110660938,299844891680778949315307851,3763492480381300654498920671564,1393958759223435822679073894143108028836177,421298986486506792241535380143444625480673642138695159471044438354,9612578370702998484461161738065113343797494927384997767507,9735178013972269593129829500237138078486994057159685941588,9833257728587686480064763709974757866238593360979436480854,9833257728587686480064763709974757866238665427370641172823,9637098299356852706194895290499518290735466819731140094296,78947109268331337369148582219772053853421865574210976443443545,421298986486506792241535380143444625520292559689401597143220889946,3451281297297463642042657834135098372262236623586659932388349025102171,3451281297297463642042657834135107012731175279739600561708156621072732,78746242012798963584705836958229408523270886903499818968328541,37548951407837964467287114548621153559705970635660291152327695300028934495,187506403315654023711860980447780878459223972868817909689204382808661165756249061517306209,3451281297297463642042657834135098371937678455846385777617241433745762,421298986486506792241535380143444625480636160863116253528093665635,3451281297297463642042657834135108341959190857188401720269721390524773,3451281297297463642042657834135104354275144076478618609019028074801511,34236113161378493849318431734728181352499459603685785117086857958490122602,22828256845610868782923046655228766799209324475220504276689398933345531403758591584620,390826574072380632223310781083311764070289974171764656352235844045328227215730,249913362429097902845120813522861435252,252573928623278292400632431446867749238,252571493783262160838746321667049924984,2080011867345974132076659447647800379877754,89893234766345910418460086647940982112835218090365,3733773453414660228882807433606,766340952224719037517988093440875567093247594003671431,766338392991025825583723204831613506346025994686278063,187009080079244237069705598199634057619122786101028153095104815234109312896788360764631472,28272896387460822155613452977234725856267484487774424257490000984784021941,6277865080625612153435564161359338390049762577287315433917,37193104116046259857856,304685907693658659294685634,421299791304142958457696636552969800189265109546188822721116547577,3451281303524986114618147525864067209145827551337285762593001559534079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 118377463357498896223788764759751695387693181771399582359892319248346310331264510035553316640869478557963697861464595016511171090739800179889555384334004466079322606733584496721498820759642233015406100076609983660220882597067092348373746021425083729899232855988203529434380421032643481349859311419406152376999502280279249309669605939499950001288112654172353494259767294446282181633924398666298295101508063941972148267353158633887628197947999036270131792054882153398273619828612517900094640398818076979524028454890580177740231812871895864044982338844510857931872346374611406899422872149761132273497589811565583125623998627954714487790032011705538997741982269916647518381039305182362834808242720159555813562709076584631795934012118218884311661857928221356093929174937055718179041335733288142485276906611258059341858046527724217184977555061845516025550166889047560894424492010170723758306735153985112542543428204919239088510435817643864349463425667602148435648362988327853170976452913668386990255178128935259670326452662466627109262508030584750083246007555244114563785163663695403708612150250561841984155009774840795788686842908808346374786691011252949769712828377765699947912922906392155517805267649206138152471111108119502511774860925294557505404132338319753103495671185640959476205411050930658375054711510269641416763700175795008617087642182817097179494820657053173844424473721442664665233979577618626816613266660613855027085133463364442771540350663273769470880015166912814924791371508943632570991997367312148911208993080416222426498376793393132261530806092454445755180359363199337418360556298874919540662951541764978374484833595429720945462608456411357038202319061227641740808407744706086824349379595448910624026702875927790777017661090205196677342892871986458166748291673754436013787802453193009523701344582030650479817958100485187615655393958535602163442202517235567815777788265671533942870915748388363883220459228500846139912578766952074336561303064303695400033702409200248005946266279788043666068069812671078418057800569550652137642438457204674795963846867537236641458656828637938493009608820504076555451150594370727390932231679497451289020198639760622982286791562933877543422135811567226183780316698535301068136075352200796593912473075849330461513978007526492668306105011301880202550913490268179804647553343023305279743236488209568154847509099423808854282962309265739487326984926302215042603400209113175947180101226930237030490782136786494470537290598472816368612819304925931291857420203039917491735513138990649923021944161335591002722545821924591127927646919477839308028592164567886736205389247118197740053542622021256612904908210463223409994114500755999869874326083131802788947039023873100830775525855216216784516512887323975369337885755410678505074788004354676000214889846596173649586294326071939311302058418926555726823488370531416542386055584948557156495190943264353546428624888852772423396034943663076592531728738385833092594613501283879712412919799876317631325411874595589954193572213437297225509457733445649958379688293118484445934710745289877048652877237474050697955984871384226208057305636717497988722668283210362861621245802384)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272896387460822155613452977234774870221980274512844235505830926454696458,766338393526243710348458160228470744979687258195733089,766338392143564837609183936838937553473708760212679325,421298986486506792241535380143445355786100094350342139158038096547,3451291181373536493490929343722401552588849752886694456276973308848862,766338392143564837609183778374146649934755216213388172,766340952224544808958034927470642475562093008364743593,766338392143564837609183778374146649934735409702775728,2535573237251014034956995242930,231611567853180306493339541724427673352154837708694856064187929028459622181817,8544958633396463030519895433592360430033199058215946437278006168386941537973567684093662098009087]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 550879821868094289982599161137256043126836666541763608474136092385989131236376945127871933713227714450799436808176950238431973647082483903377775466649557858402143799622590349077905917196413597903041351366528108423428391485513784307669246644822139787543560609107045590529775745930006062906803482480991840635433876543637388916244601807526908855275897179908744099776006570417385607044731014738324234603748104472366795083686530273009064659088577395092507056928142774306501551919718607038903550759751825293690548475007311167518909613191953223130051273362106984117442824007646768546497683168893240974446372129813240892142856334920345235583784551989974458917467102853049859594400490616842926358083732389876376502777821343535776030150697681700571028172215075028731738412062705940020992065247624913490210170163090504769299260916263309695445256761342185649196323630291840920913364083630654878256640771718333317628785497581333455669409516810441615419687633719793939373092676628583431783407374814797660720948208298106060416920736927901150988327581599607648608014450636991844563056919268748301942642168820798732344239175007961083230407481792620389308099859971703320329571060504497332488277853611075534223564768954451106684486801596846924424439191233383896590720905743749504472648274958946661798876715707708771536586592736969452106065390159994844349552343581237198818874546618068931247471117272534536764906090375897436661973839644955157760711819442222864408857171823464580029764762831316045129318804208620738252009274663264105324729869947068176714094435215045786726936159859079719531465685559101469496500366094397522919205492712676046148964817982405580812669338185550713234847317176407302547104926745280619518870231303812294373036586845318389955424716988642935256555826200506654061135485783222759674621741246340481266394877607979772153330173496481950765617194571174604754528517888200067324226384856515175846803436322803250902139878276110098365782103077573803852898300688850561661410083226132442862791883365293646160939916557789205414186456025189211017338226187694219801168741159078315591086566922018753600303257995861105312148123366864566267104985292714156769194186183424662860425849804966134823348577372852364663181602965788154737093364967664093867367474295319312118958959211880698137161618695915153926782611265047324423302245193554161218600579008286400060756832165837973692125068177350630325388626806399828080834426242924022262512588968179360998491723518706725624272886831625826773080239461423551997779603892464192021662132482866156837431812166810776950501705173989447677628395657889184487372242395835958589001063799202917054105668423179838115424420306051156055093357664316833777839441981741788132455993711919307067538471197654210487154207742160306721491331466706212934067665672211120785290732840593534478138912418997037289840482)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93547167009712504590964816696062823478361256078359,295012731564574978445978653,279812878904908067903166835543838960672,309522350427393520863947809,170161792300232058326888619875685772323,30992789678531565426005931521190948,218839925862992428948925477,3783299521305050683868794792998,2436561008569273250905637694504,17282494877266779267425920506833962,6277844121960177633255305472606768047943437077438537641003,6277844121960177633255305472606768047943437046652212063276,6277844121960177633255305472606768048533858999581925944365,51428197180695033578089107326180072428970687638772411981868081,6277844121960177633255305472606768047943437018064909741106,6277844121960177633255305472606768047943437000457421859891,31879811257309774588986,37783489987423336541243,302267762221753456221334588,265992165457110434102783037,233350282775735508039937086,309522350283216747520437311,284125610047548080298372160,280504588657459513487666241,51428098936341526760719043184980553884198958006719606461017154,766340221474003817906072956891353402997970330661399619,2337507670063300966395765468228,30831778362528642248748757804821573,41210530464960220437513503869441190982,166837667982018872508696036822754438215,28272896387460822155613452977234796648293950190523763933818256118235704393,51428098969268062657393430042798126626740613003023220049947730,51428098960288596463795220225639740063874796060658508033141875,766338392143564837609183808093173468100420338527743232,3070244840157428127490381032706,17971584615046546105624391888169969526756274803392063394415840877017646696210362871043,2786652446973983005727910968655855322169106991604065493178460548115434828786347269,93547479546856898610146634547215062965033134435590,309522350427382514473348360,309522645683327904588475657,84415795418963151149918903067333930250,20771604168764290551527236701269261,6277844108440083149694434323866175538177546800454554070286,51428099005193234672260519646884056275245255113487799933447441,2535534550739234551698270694677,6277844115747858977962427407872708033800967514951666871575,85080734004733910303086432145050840354,280503998127444381971787059,28272950397867554202055236613746796201406056347606435075071871156318088508,299846663649194882280238398,168832077833656003422496531734076337473,1524568695273015048950920817149911361006914,93547167009712504753234023645353242834871772753264,28272977357814422121945684500208798326602272011995711324045445131035979140,766338392143564837609183808093174206078307061362044326,93547167009712504590964836039909459443087679663535,343795313874700177204143957535140879490968363352094157013045941129742820224441,766338392991025825583723204850958681273693412582469112,3235562230846546525097781266009625991890842716109162116741163492191743]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 79674483509686185785206355254429246876539871320264914276915645207456712517605323342269444176895549853805923296551660197741605514224524230739523418829526146698405826276097709679889861189993686126633771428620733855441613295701221955284836006379459771562342213822797263860237834627692551964131376097938062307324072400638324263509480587979077836512344685542887332803516887572412631507627936769629432079717795980606592910298536078658228398037182343916486888426481314071230394809202600663842263665473889900572968987536710306339867710824807770085443669629783962458056171643483192146776199736838893558943473227609776775401776316349899232622298609779376420455733560405638579084341564834948603880526085016112903387341270751890128227191214431242240215413136222649176955343230322146078200818086371000202376296105089877257981081627523601777341040300487533985003601929249509490196899705152424043177167362897037067654267953858953938014840795916689304367920820325180686993311910526504032345191052902514511889028223192048792368716692148114441744784320861544966558262551167758954320907339824099094692668474923844430558140906981324246286035605971908843739176459097479827742462793730598762220411094244389808500844238518918839355190158763626900469711662477342827034900333794554645479315852082598403369193477953172447858779576344174713582279116520206471885733579832846617295953184230583813464979518026075487635921761825757991769734561574333983375688807804942380134646546661432203282983762897627177484756398573434597299034193507629541897223343256969357708232083165485896081606098211710117094956807488515717299410353794496768060308935384583906004320153476444754061471302382383614001694204979062851873894785901208950142218419028662847676208768980688697418371630700049106888233160062537826844531226053739044323124396960292652383713230433094289367286028704381440318019776641744444327577084226586158990896258675453599698219129617467110867330158586167017915426229806833594695008242531745896521945210825491139326366006781085388971671638540445759955706062472207844340290847088812025520780094769234267389317819237104893281769743091233095356308583459152134573748518376054656587736695365413043615157760641053987030642061497280322939267327938415322012690696104222132455217429292373225258578114057297338424032988468095961076772255333216367567108892960375028159869282992425403402763934574763927615890172051136368893577134856687510875922270932727229342606589173236858687263128817800411216884067977330030009698093665706970416948025245341747596374569607644036223922414906751884020010996485605931279513572341104416657012925415119128067185354696602950932731654542295597516261665164764452811874045062628471881331653923035172752058045664769245224430127149588916798110232882544336522853187743728952076448552013642644272045087504071112799478951431362357812381745390432927227623424624541928049503117509145481419407165301439889660378870130790692144911379346678436534304379103148618398124629318251631602144219357533205715316989495426141707438233801752566374977772470782214976893261023812414007134615978650545865)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2416750341606096287780224249474,6277862088932072742052259389620253444347128520444235984518,252573928345868491209628255174334885513,33059375960545186328210,188770821496556687909694955023365713565,137392484038057709976208528897454285184904870014625,11419331910365295970576762211902999180068237105,421298987540989449306294936119196829551475375476072679334892777269,168832402589908665356775247361166028598,280504588423245939216592696,766338393793966996246985531324068365227470336969912123,421299791304247732414441310061761682231776691369479367402771427139,28272896387460822155613452977234812990488355783423743434833392925037342537,6277844128171514995865763684490872704080510143145847795633,766338392143581174485947320407009970094303517346639810,6277844111363354060521877468950163582015966285206656888771,6277844128170979734420868137379009173582520131479088672735,20041120462019246437595757253767138,2416750342639168027689715150819,38483145924899734841397759123819062320448498605002669537783053976616460595149188978377022993249514292789809819647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34796173708932333714005563833769658615047181905475787127351020811325204390099267653643096069656654999872544129818077196109423590133979367493978699880022565550138622407709762424222786498831728832983036116310955003909253647264594647471066784139674914650859454400142964914436419846815928655735720912820784461318733324358369769505218457592957363002206191552567064899346178093068834200716041834242647873704691596422739479581345706433561890479791218574059434300625705900758597433617333613286175945079995690547181804964598051666702167531467936108874775656250943031450994239753664517863759422657571219879275216139139764686386111253507540033230507152995529185404732429972522211512689761943118895051011848290709281049690709633136991683989926255090382877172846944727742344855981442098264534470540828493470474444761602065875475889488971619716726255149465195623713875894734078007518471326888591887078675733706286463195971119916776010245822721830691044828945679983800179143518005200992469857170297471376610924773834967077561954803994486191986768377753178688184002970868659769452593070767011552657804995511455230249028791711798333645169594947489134449602433007092127334067866457946402368374006731540869128574751224312112514867627446853942007681843748985739440341845752401952830037055790313862975667388859352349133018394319395753564844563151111563714132741516129443108671878766324256754867170720786304252603509033763727342409215608109844077627114939056574557760755168336571460961840547300135755757361303509785550883985311658668494466254042662471430482783532788660013702713125372927035094540350672588507791751332285188702318023575649738904459871991576460233646431906362994016581715317776896501596927473483886615218800629515593020589386754168292885073391737502005826765151564074330750429585283046237484883276096162192866505134139543722645931123017642856332229127157042352502524453545170970147266946553267721850071429131436488203583130177955948351414081880172983531695968660938660433983455303723043245475996815434416162819699805743344949585719099307187642939280619576717280693152283969904404051764722283671282013560010875940401562051580874598048783467339564573671343507894758550915795066242614053020772480900096974952763636257484126008732739954649464218501197167192717134013931042244128325199475821797225919674576218822531945348023157137260255766445808453454481005212044003689020649208051055376121598425785119460420578183349361353411326226835339763034250497285258366575421071608631133369105090342333532720927964774536998208413154134962464449947076704936261081878379943967232375285500011179021563808586237486704280148947418392260079440220823642021258998073925983035717755536083615276952477175490364829249596982730704423999299974930353154032799632058868642800623333809918608969432941506473204280405579633247363456537850749621078910113305530072897996087458208039734193029123192)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766338394552121549611922380051148580759584976987205701,304684728399037254392524875,309520579377813059704205389,206050785738958093707109170521211351119,421298987565497405338736126758682755549222034156895238548757393490,766338393749251162333764391651082516055904121245118548,766338392143564837609183877425070256125188813044297822,6277859094314905711394748717875910858804698211137816866915,253907698650631608804507435111357591653,256944842126093324917320670649134723623382606410528778109460373394081754296427,7009567927972737965087939436731274455659455968309085643821857215766020393228581309487432686336127312234885237,23041778044314926414897535674626166,93547167303720457700320934319587489579032983089272,15543189164459619281872896429421741352004330477260966304673632854532478992525063663751,8544958609522640682016652261524676920267000800592370430829867817106980412806995687148121039188116,766338393972394738565169448087847513191146982743978133,766338392143564837609183837803734410949502940340433047,766340221473916705620141196644703975067179840429600936,766338393035627316645804107129335104454055174677967020,6277844125980333068195742579561689458405644069489757008046,3451281305533781269585520239822422373620114783434928422409419571835055,231611899231391102084859489177399006817273135725654822440075794090891660734720,32912270382318639198466,11419331910365295970576759850593568979447198107,20771713137713253852135053656568221,51428221700628803892243624992434734803563339126762240464368035,309522645683385090199990693,6277865082452801497630965402812974117511806874719102939561,51428099088994276698332569796208766872388902324559868986110379,51428099059075878018717934175012091616152748214405295041655212,28272896466454884628692555025737690498911003595020485080326910574052749750,3451281307543017911988958695790683330354751053009284264412089761378746,3070233958939589835101693489596,51428246220538821192059903623465164801030638197005865857200576,167502200899823163720375942702526017985,3783299521304600310704133353922,1897366487975900500711405872503318594430198772022125585515140830044304403076657603,26861594252739836359109,255111833098654743228494290,93547390316628924416056970383623283346430467224020,766340221473987496315999541258648597197935276510130650,6277844125980154640456082851636495512479353721627105538523,6277865080624273934481799604019677555224621990378676662764,766338392946424335851681614563192231363461728654045682,28272923437922092647411179993665853187177727364110251512117972839427715583]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26488262161170305953817691612819623072160646410082224870966277589439628581057972302442771499023014230374265398603294497441383876401430223329718530184082717095828436359131369204202599642857988751266310764291613782790282703991412834156022858285306114589934943136768791664454326403821240494928092121444416982420492449698899069852430825559727682266386584621744546851954783116421628981610566518544700478031907701001846365356876439287580003745909949119372673070483425700173739129659245946460868073418223188524454818992863969159317974716151657659045536535279530721768022554545297509459771655918415999169395877978718872182986615996772288019435794724321477686725131276590052888480476004163665132686622976833297972977903247057382882862009511682346332587933324118232524237342670846755524525465796340760495868492286461788049311554370909827707315081598097885766489253780030578546832063225520602758456175551733047006928168979529413076568242987311095891258143045222419089932951947775119098702541506634313761262103525974617488404397714121868160620896528448417054357923994426442018645767054191324176623113161411534387686867568327207849498225902656117310349525847326208844004227268867387358213071820626380763166535487227251742698492745198955718482937296300113166612545054023310938619167821298076948344448011002182307159383778430803174759235533769826767126335322930247996748816092282185949216486090884038416251120359417728311095967604938678902051716907574574953101627211171548918745324337681246094020955493776820461180148656122252423925474360102079816240430023391162125645682322341371931761558197976842541001470515861581698052052813956656883118056910394111642180220589208751601133986978020540644210312424974519073170604106991205945478021565142854686474188978416788205977867303570911617630500583100990697678781036862447751505653792041777456331913938286827077986117521557666150483827743082795547240752349534900116814076118385420890423571451242100109470983833753042655090208429375257608419420269198054776524393255609794636461130703588976867564185896095805589179216923589681823827404895103637635329301931707888651972774717418869352102044747397497381841908608262337924201262208644794600826661281781441178884970134465126922875660769490628967023498680473475979493909099088384732902707477539156786463193712131509777404255696777562874649332502047403705702055738947457683753618990009877256896154269211852483100504948179770680472599138865258932159762177084852754147789078116946494291106212115576888322979278044394845098686090840012958396051067742494031550340832662128750544321158573853584063316714862951242701492778558781438291309520727764596243104780605392703770621337795639233826881570275936381481837066092765948985930728492095988465206276026100587529706579518952163603676757710824953730146245428312378457874789776841287907320655432480893614685591845179990537322628105132820047857876587758142775480051461029389346298801611741782878869767663937727155074101559315049727908282718881540)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277844125980333128102054994421519777754950711832315933283,93547167107717814353840571111882576890966950261380,2535534551182064509054375735941,170161873905243075830731841512727294601,766338394418273518289683085901989767603898669810299533,343786037819669915985881975197519461252387084884447892527734210770741899342486,421298987540998433522458118520949865879740710605480836856272368360,11419331941602640698871584247911180993885352774,3451281305132341066516692743782768147233896220835850911760995590058823,51428098936341161162296799333916738738169750752921719718327121,6277844115747858972514586223561218079722039443209896833945,459410703171459715525686172,93547167118606850095310601944186430006047398409117,766338393927853130553445482808008421393387984107844510,766340586849135476232305376549434296437294898853164027,766340587027840890291530433006506180193530601835049980,28485141916205460665341,20771713103860232246297200839078911]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1778887199658558794461665174988239471383411389977927762299039443913779997797211781556157128414411374267126805730107881636546351820099193197202484069990914153050968358056225206510107049952171203352078782447208136456589674543251561649525872164423379058451370405242116437986856482266818185383451461739081665310191995411797567210498943814692565575553096584721236732471808797175047525906439174043966322667225111043738278284155229483366081808635442111334999599392771046903537171507193497183942053305500521798540198743039015807994317580701187810999724117056394472062551085059977733731951760506869329309280139357299923840259542397315804786785021856873621955733420687401567417929340917711237421823265232606803440471598566940131939857493290151122087389496669146742834663868785137635963927161637250886547827478703211534310965196626814799815666755925113120379901150191674474061812866270072934375181974729138252101800406392904423593078996950970467292315759798752288790124762057004356758124339863822504409265244894753568280132926453364673526690449941419397379972191836570967209581611485189756531411728671553776409619027069166748770323234424821377641047238846633848417552504315576483024667300346545058835403564419512975090698418599974303991816330990323020311826551413922689927400371520732210814331182664324946333166518394401209442171469305930805077927859691803146408368095476351170150010580229717643156723791410034179471599443725066553558010640687874099922408681985566432151631744116222474108425574891497802073356440623159186580721456195960010422392032441181446485962107586197410174780223748690870912816567988643706811260987378585940833479790816295205551048696868929794018247212769099378182062967618669641718296087337552643767346910197505227885160109205043576316302654172934558392445547716597347700897727583393010659846759299001824392435235321710060217334470144421562050790054815304877402184945705954656127376012590559730555436496709959921855585414765773893678611148566064490043160285338046190534710855842469554490844140516686749487315128935407005995711936584270343752326233910962053272002578003112828838537712020466987320695256195010757568062923237145555937977103216773414643963029850058407485070379089543878321876800188671804325435379341792951124572440251581836929400903536079852775165859281101667367533241999410406853613495863105178950630244514285394058622006530166082720690557802790773544755450333502072733323065370180631780655773760439721881631165741624473616514042382409554004343444920933013742999103858198160981907145392210409410789614264742559856734929873748038469498175895073938348754521304301067209741384384731844742535763645840072627713450102051688476530302854703588640273585558027022705689412544632173639303508749930322445875106461881528570277704446160343875248148568250934634616557219799180672934264332925358204144004010626536888511260039212712604)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766338392143564838938493121683390657041530316152812565,37193104124863022019608,1043085767763994223878985871768149038118530371165882415862849248220068619926572437410071327769,304674987437328797353292834,2268180606174307294660212995110,1897368297448150711938346827247318119749048296749035373660025444525989818867102943,766338393035627315980784451118312753872319262599394530,126291913823762467229681250343706866945,12750435730181480602130077942301346346383134939307368487579017810420774636056712248534746020787648,341072160728170317655642030236378338412076068563517844686906266372047199057356,6277844124883983778300401377327356325054651514840130762189,6277844124884162314930418519952858580736681955531171804622,93547167009712504590964838460122317942577870648783,766340952224795288682453122489224602197692011257771472,766340952224795286023997130919392856390077890697082321,766338393927864043515777704316624869861784321024308690,93547390316616960877267556839383070936790094722515,93547167009712504590964838459236874227039812171220,766338393927853135870844293296971821221047660516718037,766338393570932322336939622724092048984295710593365462,766338394195505629078778840629761533206540305921979863,766338394195483861641606694196725588082931872875394520,766338394195483851007295900568099877231664672756446681,93547167009712504590964838457761008584960318879194,766338393927744240196030782499701322110630535691482587,6277865080625344544479889270534875558881407638979424794076,6277844120132363900844836761340601063058435360553709581789,766340952224719037517988093440874091317692900220581342,766338392143581174486109589613956899204331012915705311,6277859095045968696920220884226107930462000979562005771744,766340952224719037517988093440876452536963132062152161,6277844120132363900844836761340601064534301002633202873826,766338393570845201410539062526192342997615850821498339,6277844124518474618941663171387740055968012295891643512292,93547479519597754999760122982256251690204897457637,766338392143581175150966976421658655701321910071309798,766340952224719050810754878639334204343749632094615015,766340221473965722896814586444192496386384354325804520,766340952447851713414321230210787271675266099765294569,766340952447851713414321230210785795899711405982201322,6277859094315039276287214682509958755421065377308756129259,93547390316628924416056970383623283346430467225068,421298987737169835374704841813309761120944912931251838995668907501,3451281305935859167415976996126602095409328467422972106194811252094446,766338394106259108757527242601042487084594564947490287,421300393905909556675443834411709359076196217687374627000383092208,6277865081356675215187609750248490396398600319656294856177,766338393927771462785384457576777211487604359737095666,28272990837788358495224540569100247002951615700870297264622044931684021747,766340221473835037852161350570701115831063356802577908,93547390316634905942038002505051350478201728775669,766340952224702703964375888394630210555806407188002294,766338393883251653449151021723395622098593299186824695,6277844119766988475174569248591637181971077407025124849144,766338393526243710348458160228471335689828782619473401,6277844121594757627876700552544579184332236666853222233594,766338393526243710348458160228471335689828782619473403,51428099053089567312210553163106979622214461076086091115378172,3451292826878535326080472988274707782235754862133644554580458318050815]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 35142930036081542215170502181815825243872653652357899051789616747695184794313636563203311595645747553814389784960373459728850453322211155401401904918225772225734918375789506813692489804646128356305643166914316357054016493479181158882455169523196174800518262168151872801689084844554008681715876514538338357828234876616736771870119242675719011078778312366646596192049712621663747982899609638957799167928331271915156494792052756626660762362804189350457312971246563341960920847492492138995755736887829891963955411827184034223110789792835894289300233007301117644520827325133915460138445581626664980624789207459336930025615584681921659170223819485302186297466416798310177429655987521741237099673665508984990504968191244958575969074655673537030057242325411076959496056230771366253884958603905078748020415392227614260154773891595986428810021632610455734336255726954356342162859295610811351689384447456315676242215399065302053096303280884166331298018975250405415902268555118672951732388247177234037896318947341663389617331291293537354685412345093508877003964914903509701199058284660197060281379843069591750027381495233508081193376221883805674974127796808048028056449796007580720628094224938227342426397333724536006463183866564665571488819206994976666956670098163897616059812365237558968867214670599899689304478670434295470320820510731571769132529021645373964830207755484426339476561149567773103781390611614203063162384415201160215035288563811701426231067776653652150538100573510599253747348205227408470404352390019392651777121061606644829796531302526628072978279555273659409443894665455137909209351120655055699178193316269764032545790981680120085760241177481409785031805298035441629207395099331789534945543075474740752237170708903505773845969209085086980899624897253642956622535557373108155557432645385896969865853038218345713962369847604968029361672350308090300188397937897421573764850056149389307096192543741182109491912701700171472545244063047632218379665386885442249912302582467795113321551206326181514084836149030106604213204156869789249513872408687247947570323828880874402222541478607647722955340717051718598835824116555324781444361762750942868418579018243175925779448515111558251207384872945242142602649230334665209629283318018975059383002387142680027782391567394426394497170197974520624536653997083176504568798667654592994566985758303239078827603683685009822917201195599370181927979297134893680875152727657963715600227582473236027578686729842518382984468850885341734343561576528731058656338498102608395184512122086115120948736526039434253988773508170597298166753006844000446229388491743194961343588392127767000730652927479634874921787557159633934624929451007951831253412986318389462305399721163741522784186559432578350106912917376721860351038970207632027986360691042959693059804697966787651361957412357428365823388063740761483470446441170141411373689015016147211514438421581757845273460902632183617338839990148311337003580329002365377018914342657960282940587767746922821806820840845570260205)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338393927853144510826265898924995095793552338957885,51428099053089567312210553163106979622215198945849039497443028,51428099065062188636022331069237894232357833920419018573592285,11419206705729778805745611689686001531279062750,11419370058544647827119155637482441593046415083,855667257357489679039617463205645945778283389933667896475296603816921576653285104438426134048703284819697,93547434918107357938513839910819616264314733442825,11419359169508906357088324809495003776463648523,51428099053089566197048066002478927728585819068141371177809683,15416433932924067207234252601505681,11419331910365295970576759850593568979447330709,93547167009712504590964816696063111706538384537538,6277844108440083149694433512441008147192121164012409567210,12750704625894581958646480645729724555599574903132326978217653417198524934818676134326160534681595,17000250168933681570164660934758210073435071383876627538955177055347666070333070817278,2831116609241112424770562226899191478784773548769805670660281332599699366374520831]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 44754923887707330884484638502458106955225633205442921766059459114029369594451167565369033580409426188215368147217258746048286683458431185342352644398820103939643746338068200357813247380248001187515589052313181785910664810484801337348284707184105675890434247473104258433555260045324830513608830136949198136560932730417935082580811912054671169469154819527659559097197749882033997357586591910500674892511036427060079663428135560790294739300989952215653136753247370930969094649284302076419263002181442158862193240879308586904789117892971269617430276554350616951482818858903184847871675009856747763080240334413670975468738411959908643954070827477689701868021144247995617258243662056791439199881027099809468534573907325929334369253397503842299163736069176103425235126838045393600691704016250084432736569203560088450330019793209546914116848630813517996587894849989645339688538275831521673411544142147986436706050549244280898509284831720087305519089830911356974965789298283758856987793998381903678344436129927341888628727700108576452550714498172280269749519077989287961879792832313514530546728915344500398898181276426091078437850707849414857162812472680581763540295586244930104148823181539496161973869130118512242966830009028608704903637123756502957529638113791240530797018943732221403425568913170424796921334544266469893171520636912661807697637093996014275778652063128506730138613906231062047713041824121971685580008446692769830906879275906317558650557497790396307401927323571790032808691279136949788525983384891213896652797029989200004071520343251349018599865556504077835581313219783527037604830306675942669690935061007907958576843998455633797849353929887627866392771897526643173957489260093705422219731960858757468595291258083110138062400367532719187801320122409607277488269720605836922589677533290277673322959049583579895501659133338147226382643967151181917160419407354745886469572150060135213829784039561026609726230389425943667506299462493888185582193175607298984325344351895653705442262353111705120049787700392140218192405444359423138449191398288998635773291506162874590742395615083941401770174946695626067798909583036928614857498945228801716453898666329317047226474049499469922328033640750580019971502558708350514074225214472148844034193949431699500964579383579785340259902293287629673375408158158036205679544518008601087891287398321480850176677461368136902666664889719887911483583934326747161719060575084259401855905337163899392457619861600356538747640389149048759112025441841126498880311625303852494752060346325572914109464230988913010520353204331015226267042727114352898824159173996898062505711318576956299680982022112846991781274500461371744065413356926464888381203586883932947803165031396379072307598283711959311152301884408118119715199855962773421461168356024956479083061271615826590052356222972819860406357143713673363909811661483659848930155869611920660103078732856008656325)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421298986486515773900115331392900677159821510884550173537223817550,11419331910365295970576759850593595383028103592,6277844121595292949220597598250467393959355104363051465138,11419331910365295970576759850593586586935081471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 649629330347562286234939016900134121327753451832240748475182183099978334152184804442612552035478877198158816817533694177340898736943245143719279431831863576478949088364882303792048097400445641101395982250682088965187407593803463564109761316703577971943854972031546256714749236585970406650402198315686102163368872059761673913969408999842203049514999682751861540072490769007830985532938592421456682005326381679610221440796929976959679764171272524551092038105743980489836927438148464400869405780704143940278855221940573155388405776671527413648381418161494585218191119019237698028660050514202620165387365295014753922550684010685677355676797471821367245059832866528076881953947404370737203356342221347920708537544682392011290382796673736123492376339128652914304664498114764405756610811883892914007804079540015806795864728213295120104698341505352690184177520126051912136050485850182760509959432299262073331623835370249664391837613200277987459128959485982849586965240438671942189988397061637989331988562891378814113676481022872160166799621601113885541934093504821339950903397417683588930025338351301679671548390646907410298821191445992572402755478212622724042924639787951995679089692040135646375533114404906866656203952869793125857163660245448246728177343153171285471220920578148888926445047740116881515490361790375236451947691774788929381014869411666208545866892335763503071011765243569122518440243096960020822165280833035669133454472045537631490657420628062742226989146790459863908244578429940914043483559650535757101296254359816587335495908630325404649617361220919423141281627550799726654357143579354237556122778460704883829239348636167341618515148999429367765855587995245792483923027420275957363800506720046887031141442619954023070176953159001285515204572199617949544552447357064619172493568412783947394565065904380629353674462646477431637127812175962895336468378169355960739251673612373697030786913644872410578182381584312791272647120775536297773688074489523442525429255558038811608704575988201003283052829514271225607424293709292656265150142610397922369809875015087835013563501154942647976988928315803132049810094867410890717548897883768049707177572398328984122233528346440666762657760765177531349086511348285331352855273069804018002286305604217688636575073399284200949241298700196551733409201522567249165594756210477044919094343420800952547486958730975222803755296995954876319170673808874746967169165243649812361879601885174284818140742842721141767616373841064473135256637378411358994331700029351139216708226470969525077452131716593415098179072719886176717480786093817391188470347984750293141661289623391498418913605255997149391014631861226986989697835653969433161549373208916813122912330706726688359502072705332811269563508636720153387989447951689077084899679597519618)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393961414839513668283295880199410275826297]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 122 s21 14848 (Replay.Compact.unpack 122 14848 39869831326535393727096187777454304451868218389863736547350388881983587388707279362524572108085188284875001649783113045205429169810925307427234062689244383227288221509352501219798702917904562608401738541714274794205009948065713243560760792489763468004224104718001656787715805130358533419175855623036860793671871485185649946302425449848249731958857806213623061355521719947305738895491092475208959337077486019574523953293898903781748734587502463917040082450844735306482173324268254910072015448015077052500916187814464417430424507114102935039395692565360841582942869002905678852269887965881048973077184143018976299440601262123556505081706759008744661513721838)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461824703867042863945437449698382217130850609941176411557462016 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14969
  rw [show get s22 14969 = 116244402085899461824703867042863945437449698382217130850609941176411557462016 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461824703867042863945437449698382217130850609941176411557462016 : Nat).testBit i → i=55 ∨ i=112 ∨ i=152 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461824703867042863945437449698382217130850609941176411557462016 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461824703867042863945437449698382217130850609941176411557462016 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461824703867042863945437449698382217130850609941176411557462016 : Nat).testBit i.val → i.val=55 ∨ i.val=112 ∨ i.val=152 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
