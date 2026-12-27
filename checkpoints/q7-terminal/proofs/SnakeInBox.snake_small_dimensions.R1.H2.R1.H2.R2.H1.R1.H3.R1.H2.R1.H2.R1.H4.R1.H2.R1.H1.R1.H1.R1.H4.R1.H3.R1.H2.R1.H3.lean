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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 24740957921293))) (.fork (.fork (leaf 42334217805837) (leaf 7526974222789667537028)) (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (.fork (leaf 1187857) (leaf 82209907429028706310520840)) (.fork (leaf 97316511015049) (leaf 7674638247921714299016))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 86321931657363))))) (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 47832446984211)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118208171532435) (leaf 1253401))) (.fork (leaf 119307280507029) (.fork (leaf 88520954912905) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 85232590831888008332066826))))) (.fork (.fork (.fork (leaf 87421711769747) (.fork (leaf 120407194820755) (leaf 8043618171440365453450))) (.fork (.fork (leaf 1286173) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 105014032031895) (leaf 105014031999119))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218043535) (.fork (leaf 122608365592727) (leaf 122608365592719))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 53328528777233) (leaf 88521357631641)) (.fork (leaf 106113677910173) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 23642117529603))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (.fork (leaf 56628540203047) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 8486322021408760414342))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (leaf 57727649128487) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402121))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 128105521160357) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 90671650296583557193433100))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390243469) (leaf 130304007577765)) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 97318524510351))) (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221903) (leaf 131404458746027)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 26941055115281))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))))) (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 1482805)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 66524279136297))) (.fork (.fork (leaf 94300641436780481642561560) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 34638576050203) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 94905178124557991190806554) (.fork (leaf 1548349) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 106115557138605))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 106115691389105) (leaf 106115557105825)))) (.fork (.fork (leaf 106115288670369) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 125908377215173) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))) (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 52232104534087))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750395921) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 9150593986187843240136)) (.fork (leaf 1794139) (leaf 52233044189259))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766813) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 53332690018337) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606032564387) (leaf 1876069))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 132506789388489) (leaf 132506789388457))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 9150634525732254580904))) (.fork (leaf 9150666052579047833768) (.fork (leaf 61030211084363) (leaf 61030076604459)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192107185) (.fork (leaf 132507192074417) (leaf 132507191877809))) (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 9372081034554964132026) (leaf 2072701))) (.fork (.fork (leaf 70926889558125) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3391749)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3277079))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326231) (.fork (leaf 3326235) (leaf 3375389))) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3375401)))) (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3195179) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3408175) (leaf 3440943))) (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3473719) (.fork (leaf 3522871) (leaf 3211577))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (leaf 3547567) (.fork (leaf 3227973) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3211615) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3178857)) (.fork (leaf 3211631) (leaf 3260783))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3482023))) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 10470088732))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 1695879) (leaf 14228185172))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12482723851) (leaf 12483387450))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 15033171979) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 92369446043676))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 102265050841116) (leaf 13892812828))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (leaf 131951865233436) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (leaf 139648446742556) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (leaf 16107044943))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨(m.upC 19 0 [18, 23, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.upC 61 0 [63, 57, 53] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 1 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 27 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374273,43759341570,39464439811,43759407108,39464570885,43759800326,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,362878838411277,433247582588942,59379802542096,340888606314513,340889143185427,464034445496340,393666775060501,464035519238166,94568470122519,367281180872728,376077273894937,23356280859,55572729885,57720213534,62015180831,57720410144,62015377441,62015639586,57718050851,195732667797541,230919187501094,230921334984743,459649822396456,477242008440873,442056560644139,512430675628076,477242006474797,512426378563630,398961164933269543421546544,55572860977,58794086450,63089053747,55033827380,58794151989,63089119286,63089512503,63086891064,34536232497912903700538,239718501879867,459650896138300,486040249208893,521224621297726,486039175204927,521223547293760,450852653797441,521227842523202,486039173369923,521223545458756,25503961158,29798928456,21206896714,56109797452,59867893838,64162861136,55570829394,32174977212080062009427,208931102888020,195736424386645,208930563919958,477245766996055,490440443531352,543217001664601,477245765029978,472846644777051,208932176760924,204533591281757,208931637792862,490441517404255,486042931925088,490440978436193,481642737930338,552013629591651,244119770468452,230925091967077,244119231500390,525629111111783,543221297156200,512434432610409,525628572143722,543220758188139,244120844341356,244120305373293,525630184984686,552018464051311,521231599505520,525629646016625,33021399154,31410196595,31409672308,31408623733,33021464694,31947067511,31945494648,33020809337,33020285050,33019236475,26576785532,66311590013,67385331838,65774129279,65773604992,65772556417,66311000195,66310475908,66309427333,67384742022,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,274909317206159,274909316681872,257312835670161,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113760596121,266113759547546,279307900129435,279307899080860,261711418069149,560817241297054,560817240772767,279309511921824,274910926442657,279308972953762,270504289996963,560818852565156,556420268658853,556420268134566,560818315169959,560818314645672,4107749085576597674,30507002302834934255472677865918635,379611858025047785011482797,3723878398533908715133967536303,290175846595386509626740913,33946116849130403926196,2416744297419774144179768430773,295012731564574974149791927,218841106616742743149580480,27451673835331179581635,295005647204103767823323334,218841991844292096164040907,23909610725211147210958,4026765520,6174249169,36780085459,38390698197,40538181847,44833149145,3490025691,4026896605,7248122079,11543089377,37853958371,38390829285,41612054759,45907022057,129757137703146,120959970414827,120959969890540,398071264547053,398071264022766,391704363136410020340699375,31289353326164871090416,394124871286943072905269489,33945864629959086248178,191337842970867,200133935993076,186939257491701,472847183614198,481643276636407,468448598135032,472846644646137,481642737668346,226526510551291,235322603573500,508035851194621,503637265715454,110874169600,26714110299565811962114,37635807919851809476868,257527913381994995692802310,2079954478262363281442927644935,276870726549865660946780425,111947911434,110876397836,114094936333,4209126706414113260082641113358,473913975381508598435877135,2476177510334555939557612818704,2535534551182010454857556201745,158197117715687752731464747466059223316,2535592586705838546639310328085,295012731600610359648588055,2060145022143449308805405741336,2139382855178826834701491671321,1911609144309572047243131523354,1911606725867492890238977347867,251485055297462513474867486,291385511383846930658562336,2387033736919700929549111398689,17525913505488803415004384118575396,278084965896596592349352230,19797493857452180194914308276293928,19797493857452180284986300823703851,2228553225847193157073919119661,2387025268239992790898769662255,3268312835528038054057002471729,102823137587,85080896402689045516132031130746425656,84567363898,102284103996,116242747709,2416750342639168027681126224190,102286266687,113023684928,102284235073,110874038594,101210362179,2525669716493522697844599230788,113021522245,83086161844304760700203810415336296776,478750269027835068952154441,3723878398533872666537954611530,267197991683150166724317516,3819501137640591694,3070237586602510439716137668943,2535592580064181918814509732176,3773396000105323967912179667281,113022505298,27747218134252147839316,3783299521305122794240196153687,2535592580064073812629827588443,309520579395827449621614940,470287788290532664729211230,67797605706495997883648211980384342372,84567036262,3119739471842978618173023195495,3070244840157428127491185906024,680645826161727554313344698854611398824299,85080896402656397139494066357909393778,461828407236833154376339827,3763492480381354750471275680116,111948763509,10304702166201142054406405964435835,37783526058004213338493,83493163391,111950074240,3783299521305122734857978089859,2535609505025620494823520702852,2535534548968130914852006564229,284130628156466261864092038,25151445801896717317554086385226119,4080405130438466144045274894729,114095001994,3080149578991026791500423827853,3723878399419406515654096589198,34536232493505190302096,10304078169458791172989369094705555,1822452069906183584195434549652,114094805397,2535609513438380717717438042519,309522645593277903078920601,2535582908657588939997670543771,16815420743458435572145318164672261282710884771,24339961175909654795021939850645925,30506001937269466253650626960069031,30550906792361638334893,70456386216624323759461067773664432561,115170382258,461828554846790351815905716,3783298311641415349487571767733,30830520495764186554687255288385975,37193104078661253829049,400169500385016218778800572,70457359891139638563532955323616924095,309520579431803470082249152,24339961175909507221069350174233025,37782985586462482764227,3080141115182015798610119889348,24015403004544226530929624579445190,1911609144309572047242594652618,25475914766627096899847914417197515,696982703574227489305465605738508566008268,3733752895034952956850417570253,250275686990227881483047377,25151445798269497118827035401425363,2416735828444972180940004954580,2535607095586705494845100036565,2297850061572911867856532836822,20771237696194207157743756054925799,1334044468113315409321309055788152639492592,115168154097,2050262053862544955561947664884,253228318989209752806616308309103350267,5263542137922395176843313115219325062917263869,4612246835131027967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8928514377001429055032128288391034459398693518280036373077581109676019435616832231902406700989272550793506249123945497076238149594102681189567974013063466418361702396932637239951551263343352935392794199391515887486988438022950739119475849425280027439421981791668695179541843692294232005834243921837063734862723404011913397101756873366553382603221461293461840472129317206883931378146309773145416559411080765896727254435679618276442573150769674262239072261295203439246669284789401942444033576634883894423593411303403513621264684228799437869444627960131837400970753777327069991448812027482591549840993363715097991079247065059765218643865802061417557155449748642827527909928582193083049359297949008971580768567408179864848256194326319320298583689768337049986417385772441598303156156169934335228828189401468357690773504110722304323199174125109972611309598579252930848287416691859897100049425276579642383547999489917324330219369981399129905065180803655287293610768669779986837812358891383317011559148656016191037334550936153116126019783611005843817164748225761490540124183892308397601150474959738757943936470040833998691623843082605362043949404625741228090181817931913068785741865851018723891353309542302580092303378997661357197541685111917765785999102651495722720633714195591666677574695424263172660602735749060247865861734927563287719234746270168329866376752308933114866594883350954734301271064171060886008885786845390197835422387090644879992532366947650220531617623356304367952345409460580723267516663813581377070244878647512770675581560795923700019187301722522977227495515062654195004066268474422674436810212567720535477832109868688160764982000300159625352640067594663771689261051179250127340272075409309952247149802761324045578321929714943880597057824662158483346277596775018964494287175581898667822012064432344439902199904815191516303117789297986063557809092791664090046558817427648784205747869997274802770339516869764550198938033697350828726217786966253230079463386462683435541775104600690146506675544787149315997579089022036758620740875900011054036809215159697002006078552884739490109109799834292067887005329443470866249990350495573372550075600224861259119448597673372525549338092370707826867834837400657577403146711344327188630464491627079971115728564021952727273257220852661536647041674177231907251908255656644960395157164832339065465999632794327406659642863698121800152894216447649270326968688182423404843522848276370902954000671143218770594566519804698614663662810853155951552499916037201491556555071303327851679108076072550286836344641172321211865342491290253328789427411985108299906404349554012579906335504144010589345859191211015337017780631728794050171388090679254121430599637260353267572240059185369234472456540573718150804538050711463334298889122238556812765986406251010598594687927821366346677639504402614121680289484453429934720199223785539336395818753953280962618677781443351416219566548984646632121495525243307745008646761850263720753268232102263570691950325818874464053057570453069756147061228753159543415545194299982396546915043284970763109339932903471140914147000890166232125630714182525860016598033696328433617632594134883118232255399820450815898858221975843070540686664135651066769098967832661674260733741832890973762008774216507871286958249443373997364029498591395021281108302468187180331224224586785639114176809438098465201494250233826896664599139560419877441532884610216581964692179896114037384573932504499224269043690155447146029902940141481616854197483419591049578368307323003329138024952622641743598877389139121311727431109165294376240969080547211071720130252332618657474320404481510107876158630405980926892187822076590894987847989497733174237144455013982510551917883846467489205865419014471805579640094368680118083772389792016831233534955356625852261164286852682410891668960663647469835723055489272927313275486501234355474092477186984274153182928063794837261134593061631331689163055710636829505269061879533584845103966858228205456244542702824817092202100800278686318518438701206996904904626777423113564590283469893307552251251454015958620918409917208248902199001317735449390866506812898113126149281285122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416716485631858346873209000482,1393958757519396464631927350457247476781615,6277844113555606521965408416559369088964305349306385928841,2069079638104417353813170523974387872731794,195868859424670205243167379,227305210955793596409877140,2535573237251068093547833954966,1911609144309427916661356008087,170157979207225363035594159833770103463,3723878398533908723922275439290,30830530399284500837703066202313403,25151356598887265412911171535934146,309522350373275547270025964,2069086951617307051988709633192073031979878,116242879434,1897361960098271687472959187821014117889563510369655853487025184302038517021578239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 297912249112793252767684690796114310481003859497165308113590294748420599869517020102172721830806012959156970764438757668908203350912078127018907317769294616209776907630100884142718349080501921004690466014629056803743721106432191831033973977264004287060309839958405885058340011732102918771925356677470072689111987284523600009670811243532920115676064421867698683035690921440856692153930952263862673488323313359067634098740083638269964328765861424449434097657992410654982053724731171115651190766629396454191200705598538604456376435274281373360725577152058917876680453388565590393124175104176241146039155964963158405268553059830373472632974373317928109799635944489616144011861264963571416167564764374337169789451179745800475948924256979849625868464816131261443668896689378664383513930516492311716456431292079968910742165669110867570527138022103436055130996752361717042061905049896144881819977081539392998207928382328365949954672470903508557788743126782836336732848046953440754230134751501749921052009058363215942232769515892128763863961094972368416770352472103171382364732284972980563805250955177345860963012224924873748421046944972306025491505236274475478888928822927007582085798002057569061218607104856858686328735351221666161804287883309019260611125142918082167861145205855906853014284863387736306932800285160478363125357435223958131659018399134549226507789800946787874116458949497574987828393666932897669301447829153863661075599096005541777731937512286067448248825519380078099487285726637998938364750229792100193526733242083244236270027048594962397348425837885187951709296439297175751601236296292325997744300563577049949747545194249753447327357695631439166635155334855513778698887439616612972496603178409204086094039991061875911380810843170442308577657879775503563726876712936507393406038854978785856825157653214792245714213072650992401282594514169145227681463929493008540073697687567024512116906787852519099842714789177029120983174503815161121943901297582684393851314692100886918847048087292568691123530850009637568553727887128449164694801338392147948050848894144119209430811319853028759263689515544302589499049126362206251289618758441177775765355320497370401095378965412891241909565913223775818121193830280662425459577225139788961820345044089484890130536657646692338627614925658894981578232618993900672488886510176036438944994569114811652335161994635220411374067694855306872150805019590500831532883287014651523968114999222397379817092981170034087041708524926804430383608147707698359709343473214685527788993201264915623727926677163161502608095121607125324579317940189992247801677531038083696668823198379860304413862568461094812846946204819649543271444971118368173528493825982067757535901983912888182178463070485056950876889754824676653196811068936649808451337577542343288922623822550435209731832486443191993351982775157933)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25475914766626949163759140548285445,2535534551182082530045391049900,3763492480676610742045980365997,20771693319789193766449217236767919,84566512817,3773352469772257303686535320755,3773352469772257303688145933492,3119763659953011050723554497717,680641837828544599656069614922436250604727,85080734083956028483959120700346537147,3763492480381408725488492254401,3763604910925408868345191470274,3763492480381300654490599134403,111947453636,113021064389,374776154674522877107836103,3070166259093691429063660082376,2476177510334501825987165656265,114094019786,2416716485041508486718147040459,24015571418791378817272311907095757,3723878399419406482655862363342,3723878398533908730519345534159,309522645737434884140307664,4209129124560900398920001328337,295005647150034184015811794,307104349844871064906372309,2387025268239722568324058223831,34831632655246777521369,111949288667,3070233959382329738058779628764,3624823851101936661010415195357,5149859945552664878946520334322370382028654624297144653827790552110314,3723878399124258614864468776175,3783299521305122770042350179568,32470161148251430589682,33649779844097590301945,35420667275173707650299,36601258895891119215869,83086161844304760257265753474571834624,3773371812585659403318149387526,4540129834176255240,23909772878986988360969,32321614270791040505099,696982703574187872805471228394173193688337,3724005336778040008708384888082,37191554706249824998676,3763492480676610709047746139413,3070293205454462144071110169878,37486702611429177890072,27451565702741574980890,470287197922664710911759644,459410703171527897864082718,680637185043761743939122031412482794525983,3723878398533872701722326701344,276872497779647279658538275,270826835159379685299524901,51428246220555630557409712802116746015216932846477874067903783,51428099077038464606049796988952967286311724453479345657976104,6277865080625879626251706912546814558599411535220766905641,6277844121960177633255305391477129633336773367460739650858,51428099080029427483752925539818816634459577309802046240298283,51428246220550149435588007291512855724133605093559521353897260,51428099029137016353502740945408656097011460454882362082956589,6277844121960311508505228894771179248028327603437563516206,51428099080029426814616230055992173345772929253728510650586417,3763492480381408751883483223347,30108185147923100734772,32174472685761461818677,34535655966782998517046,33945288098829181195575,33945288098829449794872,34535655966783267247417,34535655962384952005946,29517817253581004346683,30108185121534821668156,233350578013739041103418685,31436639013189729228094,285340291935891636538873152,360275537912893099765470529,336094069753274360757032259,423138205676134613663028548,3070244848864345375677988148549,1257898213499503969488221246790,1257819624170995367112986006855,3763491271455481050856539723080,3109856503562975099229216085322,30911660032861337989466484223645003,35049271596843900279592537636476236,454574852247050402700891470,10385831787687244639828752843969877,493256788495342665231177046,493257378863210619048629591,4129850183324784999436325655897,113023030618,105504937307,475123491568991181428036957,107654649183,109799249249,109798987106,6277844123421857698325868037606008413455248520220346389859,6277844123421857698325868037606008413455212478229187892580,6277844123421857698325868037606008413455212401248071685477,6277844123421857698325868037606008413455212465035048359270,6277844123421857698325868037606008413455212469433094870375,6277844123421857698325868037606008415226208008890501272936,6277844123421857698325868037606008413455212401248878433643,6277844123421857698325868037606008413455212418855559992684,51428099059071858264685510964068420938742021828445615559153005,51428099059071858264685510964068420923025543451597667258209646,30255578934535570724207,34682797512225863112048,4863953572553266547,766338392143559393091313191920001973041155802465539446,299849023030893115283379576,1267804147680352996499180033402,2416677798529620899475105158524,51428098936340795786887476578208759635797072352613705727808896,24795342688717003560325,3723878398533530386369204688265,3070237586602510439716138194314,51428098993213305304984310769871105689817046046980269827397004,3819512132756706702,2416735833167861145145346495887,2525695107773648276458404779408,4576066273292424595,37488252071820866033045,20447046011897116604632826269275543,30831778316589461103425851427263898,2069045076716243036212637385153928227755423,3773396000105323926129932506528,85080734133505068915752721102109676963,37192960029468036306341,167502525477800362327216208234809529768,421298987491928640641463105743824729213836399885818580566999274922,34683139858365310703020,302267467019820483630142894,3070244848421623515705372251568,2416739461273719753907621893555,696978715322273227600782983254887592302005,27156778182317086840247,3109852876785534289533557609912,2495977296375096620248313238970,63810651965122397204138449283530167742,2129510768264001333967905723842,222468326869541567297983940,51428098936340795786887475248980763850881199448806645447398853,3451292826878535326080472988144020743253688037895017366974669684184518,6277844108440038548204038073985601255155121464030721873352,162184964348604984166547556927038166473,26714110365535969744331,295012731564508993519982029,268409573888093128766494158,34978377824552296486351,411048357058066173695497681,208709403989753979929430320979849418194,218840368692951995351569876,2535592580064181918812093322715,2535573237251068093547833759197,1137536431269122218452498237037195407227462534208558564,25151386309447765522154606459917798,304684285551311819914483175,3763492480676610673863373526504,10170294133399294109311005329425288599973434858,680643163324250194075370870743721303119340,28484961778804815500782,2387020430027524740010880538095,291384330143556117121471985,24339961177118137820708011818653171,2535592584786602458074896569844,307092543226093552830649845,3763492480381300674281539540472,309520579431733082278368761,680636517184281176642360187802761217316347,392916535835196397548017148,37783490024808610928126,32026574447605503366655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4313608958752921529352797385898043849161232263600153839089093854026406541094076025080941580122399209974426960853809265394295440383689587265937812430387283545959266562557840438515322223437427293107989606476776839618891803441427548278160099220609769633546950361934213308758319580889975993033449745230817713697579633984092776294653248277017666418373108666180431671945043530287371852991381177066077382752994974483044429571641499350153996932155765248418154817173734978259491479062443880245327731612418199491170190183282319159818590852162904878419545685664911168410202369983623986878570637154274935465525102369029283533694855841361007083582486401311470572079684909544026223820767910294368105076793397897902889873493822602569849030906725173599614801634222425267654194736283713426207279742216679118272302601947045753189696670113887160012809312721187218409771992513241716058048792892199003346559058423378962078227824578410368246059264892259030839339476428780959831743964690079548225675721021974530723498969093399905419866271870748136495916813171668894183994218619346709323369581174183510369365853400356032908371511282469035135478426335049135249189750444802529353365778351900299944521118341937453389554740591671011394539889467726943356683960240793811896868293944288400921171102462735401261148981259055240388201097195751475045276896268563003487074481230827564059957364195463471961193935563691861014282655040160335093091021105956047112441822932411863071153887886664817796995175423464697013579676941221268813133054636592505084945774327328857635029261331490020209097633026990473215127565507871697111751606419931915862739709973084207455400768108536528960062638553940141819020355629275945604509058851311232262223958398452420109005744295793214653086888926651470741090173298634637985627360044812816821957379297348599853463007206180772207944044935955960492621369855971315532254843951665742430905680225936881944460853525348788443206751559865598038438982181857044775110677989103522351154481813165254500778220258605919940887874551471573348658248050634871062150655342173613305668788364287401150452269394697582765754442222103393192295818426363976777216656572602265673988365804498059355515444225458594295537738697027448753365407807790475218865686072266535791192517546528117137624368004681105048626461052095405138146885892399379468604036486595550450498459436993565699874521544849424927145238123563080487762189058657337847839498903168883598819540114078055679679332678433209529003772458694330650337755729093964742187612436880322244441959099274145246757665764744147256939715363803704146973391337600348193472829370926938397039165032463700618172757718605339704525506665642313840585202217590669348360513461264017617842500364879935213836987128523290547406821590275029112121686155358546337019280061814685898246529769823385572077292160180406799241264723838233227912609421161271220643661581704342252279332895726000815110577310099459277781421034577783512475472812358073266655667828592397728494053057245235775587797372048934335126841532186364659186856271598616787216956089583049560251009696454406993276745629646461333598850074650691433108315877012247375884160947772475117800880135147058967614022184606043202094431095772137868513180642330506026828035733276371187401796392731851625603730114445673558096849895078979988414191559289007995632496133588896592372623987397922680817463120410767561854021507760093652718310953182577175675835545478054062593952154068907023758261117725182040263487941582038155248173611942691007595474995983066860080044510285730731687468286564306803316177726512862338630034841947113741708411902712333352376189284607012635360)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [122302606976214152304122268360259016192,2228553227175809090344280790529,307100218566825491315856899,3109858921414632362678089487876,51428099056082722486949385741224797361716631976666055933924874,3451281306940342585600394033538320453293251652928160270109035533669900,37045314008291889780238,309520579431865057765004815,696981374021534866810227271243579339707921,4080405130438466075862668056082,696981373615698460698393135481845244040723,20365995605281247586097345128961562,275662538654002191240336924,34831632655242214118948,19311062657428357257328349210711589,32764840562511371802151,421300393906071203873617056708668173029828908398115125219133462056,3783299521305176813237878625835,27156489916752268072497,51428099080030888985412034514219960380953949567648942331237939,14929656121781454110424799922886198,67797605706495997293460516603259196984,37192905966481298560570,51428099029137016175080445803551465918479472292538745160963643,2297859734160186512993977931324,309518217906306064357267006,461828554846816746537981504,290175256083412164899935810,2535573241531253205572873131587,290175846667452899757823557,2387020432536444081214956377672,9367738265731277411833979673708073549715410738048250156618,20690514167402745472228194331530827,290175255597023407560463948,24339961175909212001093382643947085,2278043023158189261682402891342,309522645232919560387008080,10304702164990592849198520632841814,454574999820996384031807064,3892234614885201898028365321818,167500902667128020416826783050263828061,2535573237251068093545686472286,2535573237251032038360120006239,10142373488557809100456557798528609,304682366206947704148235876,3763488853161210035830299432550,3451281308145349938413319325713020143618864086518084983604943179716203,2535592580064145890017490769516,6277844121960668342206476867681505481176664852854824736365,421298987393857906954321241051017080539990398601388382570298447470,17525824341162468728607610947966577,261155133526676654541411955,222466703393909317098968693,20446580490829838453245576924599927,3070240004454149668973682398842,42187652673967430688329894578991903749140362885057409045187778789370959483,24339485792427016597706669793252989,35273525729731649312382,299849025120701883803276929,309513494747086293048268418,3451281306940293524793557372350286030080199021224315257907763950098055,309522645683396074307819144,696981374102783336583550101968689448752777,32617194543530491057802,51428246220550149435566215262568012836659607206041239343044235,222465965398038978321225356,51428098936340795786887468602597356396976757788587973043525262,51428098936340795786887468602597366300497072035557379450738319,2535609513438380704522493204112,309522645521213711166445201,3070244839271966386558696986260,2535592584787124941598610724502,302264220284781517201020567,302267762492004611255801498,35049241881443712377145271124760219,51428246220555630557426046355728951061463174827634598942054044,374785747035484401603122845,295005647204103770776639134,257528356446190115056555681,67797524626382444011397843746247808677,3367337155682124784364033808039,2416692306525116194132773705384,34978125583382422361769,231611567853198413471810748274938736488340821255246120606908348617591145338542,34387757689040325973679,2416692306082340262380816701105,33059375901157869917875,33060384775652712027830,28272923437921690643135999800309147639363931144227220641598744178825336507,2268149173217337386396398393020,3109856503120181183866148918973,2535609505025548419637296731843,51428270740479167327000117327781519735232757045222915085932234,251485055405562098671294155,33797822254624552359629,276871759909884328860096206,362693684952237913229596372,227305210955804590183978709,227305210955804592599897814,37191897052389272590040,247857539806734889492551386,3882326258719940343936451811036,1862054061462415769924861597408,37192960029470452225762,78432889818080562102233055728447395557,307104349412525500678018792,307104349916928658944431849,307104349628698282792195819,3549205980934084332,3927605124642084589,766338392143559393091313073077758201734653227459909362,51428221700626245729296527417350158167509272436566165149849331,31436639006588096059126,309522645467177113512548087,51428098936340795786887468602597336581472910615438222052529912,27156868263103848158969,442483380261466868974720762,459410703171512495842432763,276876482798848542256011004,295004614078322860752017149,291385954105702490733385472,309522645521233511772428033,233347625940143951204357890,291384329711228145885452037,51428099044096946310307916471947656631852711339899766976157446,10304672454429650288379272804374279,10142403270453049909069244167624456,85080896432395979681468193672747456266,85080409565416877166995646704291878667,83085512351595613066579389929799948044,2052663664323876836022251746954880496637709,138859427645156520807110493202168964544589030627086,1017711554404873293105251045721857102048736365873600271,696981374102783342628179200041835322283792,696982703574217560389443564147258583029523,28272896471391398227048488665747597594909055491086750113664114837549717271,3109858921414614328486222698272,3451281303122761196000491437373493784552042909042111625259132017940259,284121477454383237738665766,461847149182795861154797352,696982703574088819461061451322748981090089,193451598099274489729488682,2139382856949714265776266057516,162184314905402554967696391214505006895,3070244840157428127491186431792,430393531643407235837728564,51428098936340795786887468602597376206436271011569757513815861,3451281305935908174343459581788818471692781286372482628271087470483255,3451281305533781269585520195220931976558868500363491895129294092605241,2337464144601003531920529037114,1065605694123323202886403400936096342299163153603368766,374785747035486605189781312,10385851610443466391306522017339204,461828554846755158048347974,3080127808732633588212000036680,1822466577016127052733388953417,3451281302118424906365270351326354624781315055436906530156010354218828,253901135869125508853241679,2525695107773648283055474546512,51428098996206460658237999947163578329181591578920776965166930,1842265156787323341012868405075,2505823989943959364494886541141,299849025319003227543574358,299849023337186274900973399,229721881895328943919568728,309522645611292308568741721,309522350535400735809115997,227304768017760847317997406,379621450331966117467985759,2387025266911683102404143880032,276871169560024181851690849,24339485790008722218605243905120098,305885389230764286928852836,309522645737434879845341029,307103760846097396469372775,116070898748993955215153001,2535592580064181927614629779306,231611567785727782675194291301784472807646843364463377548068561060731694061421,25151445730569651220407800007071598,309522350085040771729626992,766340952447862637679229393916854755099464546982434676,1911606725424771032469948110709,2535573237251068093547028453238,257529684737870812538509175,276871759909884336914470779,6277844108440038548204036694652995188167917731125341296508,233350430349677100989060989,2535607095586705494845100038014,1911609144309427916661892880256,51428098936340795786887468602597376204017829292658926805161859,421298986976923326443214936534405031594922069416542449587078928264,584375406506030095911927256980,33058817384418149504917,2535534551182082512453205137304,455783777003716552492947376,51428098936341526716117552788973992900517555266784825662871476,51428221709609730561612214153937798532070283529712689735899131,421300193038654023570819342796947617977825429214087449313437652988,28272963877841691565285055507443111032909614086031788744127905911739357183]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11856904842113721721195924986273190591084301628317793243664735425994152409487601975230303819475694120484604218465673795408321543646291207403674393801692913882759363702636263195213041148020067894868336329362116472325614382419645790903979921842151076519350579840483572276156358005583535314963649296404992249072074857252686385905008036741737295470241812276500299125169253312969648534211768200398696840029083383454450086860423068847944130139202478322244236212036427645815889961509999985989787766064707393716014412563275634485479826342607404594590695866826667545990582955429988679686408030949259242932438673834332831958705776408593002055369737520368777359720525075279475461525468995071524976831923946861458797701583132455641441146639429477552236469238962217528993487678114392160335377333745981218470832943365743977719864372854998507509097382404901372684116975490373452447039324002577435749693463665953650616211442441980818983164287695482025545349985118103183925959330350162806048522374292979941530777584099614619383125146798833522426503903802719684496342256931107302926004515238002603304383980325544901143004468193220316920912954111801540533804087497227601388938128985292310768265596695245560573755246396165497415650940531815156752149934890735623046459146863611565037518781742680840046631751168544002719747617904865851388952195551743457562057931522523233724332192158248528891293107185632197710703406474951699483137753681713336943699432458411206759469127918277644435160088567911366293853774490934221209773506020703918789013755749848627953315636880449264078450390025971115142351338107169638725872201451126729006712207471192042105402454643280905225726538361122322578031510516532752085984919551559117116118115634405296529051154180518846755480406313891655460915123868639402616201839152290714525366539005539201890897317114584989348150982533404289751282738257691889609526847756136923249085123561035699234476174734230432423968998168558447910080752814579548364071305414324052163108048766933838842311871620837448068407365665290210671702549778860365276796135941803161660421932212610255110819332583244701772694830689960760150632592944036846461732345839405889597555237732620088948823842778163627194977115673941928230830679100054366227075974185871471029304322228502180521896043315588299056985592182010401204084558587595485845685383251513919243666077900631142452806381710571284153415138250157041520478277933165126072261935945823178379735650992977039083843812813392200528549823958612801937314529419125866772277589131891372701515105414008179044903639745369460302901113450250411229417372994996808451905351686998130860565060978346873295493641609090493947652854849497924334683526471942029286708633140374951317452870960826265202814518212603679148153079395817974669343991882306744523284295448070159534542373336287805922954789164740053414277388257490443359129830576775091617776772941490213558138427360175971874197722197040152012628036889402955570159178698562539857099842426560324181820869326345948083922967621628088227291898827989970237557776524002989369590407085536163030599699075707968258943320762395752286070576897140914541160223739849738452262816633833007428502431422808404442372529891304570002316371739577303825202609905621167015804447892555291674992436896447838415838288001135121578919616015856457693737921139394043229939466305220353048402520518260247945908239551617827076470777531695544396947907022838884852423743482302655312488138925830627187000026061616353621696869507100881702921446479882017523786479006602844861205773301054119154683443422616634266587208332114695774682294919227750233486279483426190849423783590738579691965842027463277789076366005118927904532823107516579895778051815853854993709168591201)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3119720129029576518541408344161,93547167009711839976966941164121296164728919660750,3763488853161210035821708482767,4278471909355921905637561997521,309522350535468915193944274,2535573237251068067155528161492,2535534551181866324276317558997,1911609144309518004047871514838,35568799742255757105367,2535534551182082523448321284312,51428098936340795786887473255382159088751210138183422041233625,309522350283243142510418142,421299992171551161485259775937360733512898416190002384752368523512,766340221473726142841961827735768328236248911506151729,2535592584786602453677386996043,6277844108440127772963568455546645323141611804635804572074,139590177919436654624849254991234444822585609558445,10142403199118751949583155377510830,76740610311775209225770364081886170601430213737395414565132719,3451281303725362950624260626868305417386013363334024300512371315939833,5983584028219375745757310415461482496287963537770174323199]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3164974604042841797566603467978432226981023439531355361544905550309315628834494151608295722695340796119546656884490944955276528130845824824211884430498441682224966177551350340549868955007355298263910843268449186940314937221980427501327863398861923530405472484695399085421886248268806726438403207382711489985802087877448761262240349187422478581831659409155830510290887297333744978960417220374825567415695137608201371159532959070225823584033635310726088622157943053764673194899061092045364733919546462053292970436863849488408822968951943169317101516167467072605735281298756903861176479174099657905600710328677677753914979716358842242698829814262922298632154390723472590692042902207343076971809930357390574421296713264880043007477758298693890710810395063654056622406029583740517319971639249128642897279558991679423784212468757349618710275978053340216402313671115342264516726242616658471180455355106724165241322496879092990806715533830624969272773146633226838339530862734662522574219092184478667846368616280455878564070573043211235780644488480500425748686721275835189704835170598840270358736868375201950189635242218737635477009053203346499935756949446122246680845716653506113921981616740725713277792902558943104120135066588111901107364554684275700123217172837709984426403988749516969779781123210227465023828547954372929478977563959720299069493052935320300446816691178936725672099185020228615044345950904137122177813419282712542827374065883262479516481773008904641912297759925403012539151171637330019421367478440883773808153399210686299223856467722035862285906138457345659473242844063900986984074098833509531280312238735471110257308549987665748575943862509897401230435087301141066647959464522228889647063086940622135471628942233695177861159975262783624561674759687639661747202155016252221255701977992614148893438639385231792063961001362137330742611952443898391681153150016923793660820324801443366946182412094343600366383857882629857831420090892724971686317836341440113623177924143774215065902500158411439857242748981839518836050767063679184197777748633994982609469869981314901795712732605697971234219754487367775105505225663880120287365257363449434643516229148842035883604242235211459719871628856334502655232886277902479077835810092085571837605132063723163793028137843347519986372946382909304619154152905976723980238023430996758182085502267458088516503275247599142885913373359642847071363165725537844645816307847823555444489557803956538834442423919393367990997485761915761122736243124648682826998725832816058087895266685913947385410589918377699560447223328801278693655750877044387645781185384469899825359315888428664359210258821157431247455363097100397641049959361021512680800992801950481187270005059273392406693990784605337128490585449158799139885847011370470639412573432773161082966654999747775119103814674483523318805092445226836248723011505498522969142426073896510141514320)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421298986486515773169141499826292607281453746789990303095137737411,421299992171542180558813442021444256701770953945250507022272961292,24015571418791378817263515009686285,6277859095411343970139999683092848110333895413226190641937,20771574471503302695673425606744850,265991427082939928335194901,85080896392761338715454327031082392343,30507002271402862945360364774398744,51428098936340795786887475913838150661001840854944901632858906,3070244840157428127488770415387,3723878398533872686337485445917,3070237586159788581946303748894,3109815400085126236027799640864,34683914569881133914913,3783299521305122741461758974755,3525783811222792113366019250993,1109328481019049873395005070130,231611567206080701406836335906771688087297330040711039274981055296520264063797,3451291181373830861356533194364958582994130553846741300447834449615670,284124281611710407660215096,78143640246201842186776110776540236156892720428095983014615866,78947109268331337324547091822710817458153821924987379432266555,646734719126170315362689776211647016745949129211547310484139973436,28272896387460621288357920603494884610707761249198121355357529547185724221,28272896387460621288357920603494884610708734923713433060088164757675383614,169105443568491917841683895717699511248581496053094340760324057292869802304834637972773695,231611567206077409594228085583830674582972878787252747983195477530924623797057,177062615351048504116170011688048644702163608443620212999831666023758949489840868804401986,56377825827973983312709,76738893509677289793190168072456245912372599641980327217208163,295006385145924310243318628,290168910709783553533025126,299840317266700586930936685,766340221473960261763025947129614746496762525966375793,218841106670827722264288115,1897361958552186139395916477102736136035680093416906874731655182699767070665612149,227304768017763045266856822,461842574390338143584492408,103082735364008959516027781223125411534574431612474728339535718997917903341450872363828508420380760964,54441304093381735622532169914508087769690226269799788693920645,307103760846306308242545542,1897361963300681995675191634344218401284860764792600888547925288140114320888142727,162181069700058930071718311685028387720,1897361958552186139395916477102736136035745440260157737237632487735016482924600201,1236242590072362033366382571112953186400325769807600530,1822439979614915722181572041619,51428099056082721550279973119306240246728299007695587936803732,28558900518836120564490359022721942,2456330563051509231603507010455,2535609509748563508813944888217,2085376634133427448864734889298414429510560,3070215825937757376390993779618,20642754341856923564658678676476991120673377656645186474989786284589857104442580736933,2198841456863986158979483736998,85080734143412214383964900943617301416,3451281305935785559731490541126150421409709585480408542659484703234985,309522645611279106643565482,299839283294045014465420203,304684728327017046973356972,304685909207077049893133229,93547479519631654614088041470334988557776313260978,231611567785788674580059243681513406726677446638704670441979460860507038915511,295010370093037186571705285,3763492480381300654490329717702,2416677798529620899475105618921,233350430349677102063459307,3451281301917557650832896566883608034010634331124501101958298850794476,51428270740484649876042308241681514623086688692539877691726832,421298986486503799816977666405465181805517221986221474344450366452,299840317374745192787876853,2456330566888990515666221800441,31436566948994058132476,14686227583992420186100165029501951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 29324227044041846501384213550611636837998029375049429971655692368126875614902145494916393202181036525474048396269968389187635687171424680528039811840865182916561858412670655491767432807709608719130287453160091181981118460448780764853422027949534573522034341865598916276938814710184208177589055597197001118396601010503808841542884073856462457458119743343608558452697635245933329607088668005989946715125066724534914273921672452809713702364731722198358421750888798825368760875580176567287466159195594992816473833192427252311344830682562749702282423852841777138898707894164903884467182655002617746906937640932657160133181224710636514496810620743940682568958302050734626906629841635656404632747642312852626691373971980777430693677811606842821276012742284050178477725462488774495650117180121980651304670589068516729152063586052245147081659418608590245351423028001305583534669078307788932392762501222947156204791492774802122275196911046153539036948682823351212976626728127920759932600971244065576182956136827705179255759016341926407147934875324552050490775928763180798566394173443589739849002005514099217044729214859040169069614050483287836010681491369271782034705978526045949536305412214841688401517492037320888338012885827331611100804404522202342306762100912427252680672723369154489751989924152319820182879022785748417538045480252296159899922129439773024147109928410774074051554965674039203512339118052940496424387628536439840266975112262151557669081181590542711148701136279181164436720447473305124376001192159611195966825887829877030011809007103792517248515659193883923020937920016090085197687228088056384495056979624380283358843207785698982839761865479642164553013305911056498949603453602103926648321474568880278611216872197432270039479925766505857825889059411199894695929308885578050604119927438405511539014621773477851930259527380994299879548267472244507618096883664159040957363602574839297186062333753924762175373247121542449719334355700982383895524374206364763111535996525744110129730810821121748935895871665072810912052623479851779845870092241361327205436331621297404035393310869563553474338834972831529572528793329729310825945998448951744833226772771182139266210744200765044656844551950599754016426309761554240173386204985767609443404111665480117950120751891353203504884884476879974343710832999383445554229912841856086236260864317846689129687543540421463574160294729894102573173660915442257252359507047141739140814658949907215142593409578148826501818838462661342958938148754733075345461970445352141000338572315207868838419088263007813751582954649603058282953324923170212720160610424538799898781778278112342112160045216744481575988433899239224655216105538209839480561448337105989145694074338331321209019877580234898523937330365504046682134105861723098428407734090306216922548891100627799463588052069997728029165280943974429570081296775815628159964601287072707804055865853869331239163247571044855740070669189225912776236833486105008993312939817420998611365692699503128923712236949089576120040638586076713345719545956094200669631741201420752887155643773856532783202524472131703412601455360319283811930143001363923733284)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [144901268014102835470890397018098179074,1822452069758609631605758139396,170161873875532513116779093466077174790,231611567206077409594228112524422489191609997729068658248410718483647009397770,3451281297297537213801607166511654824400839001570950420532034042305553,680641837828475275013869633627040556948505,296213539555637529967959066,103025555505128337030660672633653074972,2941499075186286837969188068383,9220421119245622115292469123201756593450967826067097197601,28272896454933539629472697245094153112698692774582953750706726210083986602,85080734143368687593267697174912048300,259945322245334287285591213,421298987393857896356917870725151467235418036763927572529974844591,1383075041854470606787066474462213326838960,2069085621009909318234927392527706673257656,2069085621334546745573624548785059595689145,252573928227026243896474920842174536892,2270532782551742315943942316384666376871101,287133369458513521128449748148562959553,252573928583635186298450881912705522883,249913362488538367544040993772942073029,3783299521305122723869572930759,15543189164459508853931347780425653339616983654563758902808084406112728680696650079435,127329805635252296531405601017247001198000368423616752069830413893873122177315236783267023,2535573237251068084749593451728,28272896448349713594888081712503500113055228403450036005344904995913047254,2456330567626860278617019784407,1911609144309518004047603080418,459410260377588336681721059,93547167243830761041086318084691899657706823982312,93546140995724400983187529319353700881857415814386,1531978384009524547704573384225355373750652249919057833938255848500339160723149134782015446274,20771574454571847300544948117413123,1260185640645902907242815131148271986925610843676155141,16530282385046878002454,233350873161595860199218455,2248733440337309546491374829143192973843739,85080896432356078045114555475004661023,1125473186451626883978036085197965059662990455236402473,20122259999118463997752442510646571,766340221473987484352379622206691816465357067423292719,37339525052583531093296,27747164064665387048241,26714002272551601184050,28485033816619727232307,34831578539479455079732,308307963849053923833486645,309513495017302269079625014,374784861591768865961188663,295004613916182279050861880,3070237586602492414321707228473,421298987197602685058653739913756565497075550420179637351848058170,28272896458226156564948638144715992032065117997888753716061945899916172603,8276074915343749669611879468178748,10142413177598518121249085675248957,140908553385004486398664453036908518719,85080896432375420562882314982115384640,3451281304730189647812024946319636017206789948575701324610526693268801,85080896392761338567880387636350819650,2519867473371206489826498861874632704981864013544899075080438295339498023925521731,28272896466454884457008147982780607481486916657134536944875878491535154500,51428099032132363468519802876552599316164904762997391224446277,17039816640556232254009918674562183241630752070,12583341719239374940921360012588551212716605421443206994457002732860047543816845858442526664629575,37339687182169042689353,6277844108440038548204037830566976660203868928796849315147,1693415217237803623514300417198781477166413,6228618651748394971066305800974889509174456477618271034712,37487819466751491218780,25151911324185317986770918830906718,46773717464514481059191273753346394406285044620664,2535592580064145890018564513145,3070293210325411388047329140091,203122561411729269608816022,760349158121468901546904807318026002715724339399630239,279158488420023129711664285272548154789,28272990837787555148694286133582013011697843718341776557285142071621688767,3451292826878363656644322231515072934018964631250498293144411449302466,2268149173217337386396398951875,6277844108440038548204037587128542605000640850914654789062,6277865080625433747477298986353764873671557868045798710732,270825064271948609182178766,309518217906299454133935568,3525783811222792113367361428945,1125555036386766078460650792080301184755764626193292755,231611567597046003614294484126630158633036819650505137483880762080645672050133,2169089789344289188200529370582,4468072241212071384,2476177510334555939558418128345,2179031999269656954806230359516,307103760846097399959526878,299846662153944840078630367,1862080658273259230326254083553,37488252021224001936866,1393965406985690564210165728947898024893924,51428098936340795786887475914081539573823676739722143883566588,742379994152222936937484100627018112715520081409646079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 412164825251266613035944644338957428513781995979734158969826017218688854029115496242487605906931883330619803113414723566053722319971238528071546335820362562130051861255755562377770203566105684354480320830868131059548744174936803839192520322305403550690905626871930055476144254075019853491590356186937501923416814537140204039485603390096787465194196145231444499046325383900516369749710131587451637397576634917980697433577085093286586149874817772042634710455402221894104921612505557352614537819937132955109014726356362995214022281548695423972230154928046477823923223841078251773248382700359342075246599654088197837489427821690249816870074453735641709472754754706236417214107043743447585744367176260595086389668998313069652524202944165089636618683622054742703934425582952903184805873523667227714860167216221003049705842866882684552553108029103465554952701260902883239129361826131816591548041382018787550688725331299619540811215296975615979698125610617821262807079839528134201191587477270343707594006705583696870331434582257935031232452377309859710990747111543142010537540968920117239357412845039842149110026590177596836616534093093033758535553862933586445142086843903234743112912793381463603464882300650325050712983194447520483026123186185227365063336886986728643287403419269427209249937362767433615627674550964052995061065254314543086092564648231651782492955904116423221691837948990795042496364371083795704668207868876552673644284494318775079705844535323399629593638937583970528269728817567086604308941082533536694463123930408782652882552105506621384790362582154307416207202443565420175416149449151830869116589081780806518321798973739568463895322650460621368396616897415279442179953312431643694965748063142698902080520233769193988155998834259968122309545878057690198979642758798103254429242050287807878212265825353121709024854072285216971867365256915958115186545998177823532226535402215634076793032751803783665191304738643310625503876042038242343817416267833446453875964696280220958815598692056837589618748890480376894550195014992045453500171891374273963410600132030277565480019101548291332144451621730588651423533244199703635884200016683058705192142260856208108714527381947544096961329138414522532423083192084321427633653336792777683259674409332048590332988022143860939501900263802015814192117266054109702442625037153394436459535982658622438816275669967293532893256370678629577035212831070495408239045237295319015556384486414188238218264464644984090542144525109582680462121235780158567383362463979324969264694038326482159460171662290974225561046754941214977773495795291366438750259841963949800006057409081874993777534102830556254398131802011351245957372991115457106360016812058573070014256838084851455770112344014641341862429134738528134910901824729485377957692896838361865828306623731422266742900252942214099544395261153855796507146458199694295866223101509649918085606159251095086356005876056695349197968860290737919443121134580124255934342916649808846757780890165770339636899669242575711624472190083268736924344882280911791333228182056837864052123325171850699396658979339972642865340907528883390609381960645313747071840825145869020820017662096616345971577660086609058138264705269609734866018076157373973408591648901974435046059272048544)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307103759873319880445730393,10142403258362168183216707211075172,1328590646215151304936327138660667898011237,309522350427358332196888167,1495585109891330558036041604717,2248670961509864946656350574660313175957104,37486918601672763350648,11419331910365214840938347310073400410733518465,2535609505025620488226182307459,299846662856510779992317573,208709403989753979929376268988227952262,696981372966780196834089125914584296234638,276871759909884330202275471,1001911596980225380468667250389038479318682,18337061322322750949003164958301851,299849024039714813166460573,2159197151871067814095174737568,36601366958072785510053,299838989010817768354094759,167502200929480525285523491353893478058,11240866079686022160759220707562927277313138348,25385530366486105661110,307104351340303661748002499,28272990837787555148694286133671221441663270845150805132599472296765923079,51428099077037732026330459160510574335753534422013587442343741,336095397918854265183117119,20447016290455841378974566117941057,295005647204103772118818626,295005056854223827994550084,20771713123199060304879221811945287,1350356088408964166089430329476352530718552,51428099068042189136326540182386546955375277330129841184022461,15543189207887174709122533653342797436602119525484755112978181525093045031095407910895,421299791304274659485670677183519355493499635850184413584773849081,6277823172429396004341549732975760330333416909833094176767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19060110775020527038162155473553905259325257028370580469972420594729296026897957321783875787926416372552535003705304860651297040235783769316265372451954074096336417684513436603574791482622798691208188402161542300642261965275582235345908407560277170154559836220855668354339325813501069114006836600388044783830508641996473353360743873935251297990506998698322120364767986143282352352894871293972051814723481736789654819277018614428938237889964825939167039193407980212057483911526415567835439430992085895665747593308134630089568331885394880112393265876004859908097162492547539221361351659625724438603746522979874724375369950409806289836366849105949027512144179167259363991305269889977074046230945850537357780703157800318535617995674403215534595572842787429181372447571074666795908729103629942890446150637527938012652558817267879453387284511238096648914367084484556109502701348953190617286918942452788762400368044313058854270754851227661854020842896627407525760678414376849125822189995889274140426329407862109315890008878202549511320180601394753739041219283454863122479017317356652049817327622142151513775779232623058736272673074802283216993011972756491267664310526575060930704094900142867350373054985690902536300006403109089196203130922616368260397620952087188235708124690016996851718025721228006801579234623507188512605238174328835162946672231269159978043548801125250716431111884630964415008636547029047384532144164172044650660308075767595006580544499685797564417805326076256296510190457599060445268247082866058734025942298180602313250179054940024195856160706192423461750791743616447487980189846680918630549380542531274738944942471648291463924792270081043071890131586684580159320968928170940076835731567238423733610801949389106417419894697304037987806061172110491132743031329501401459091940547757827734939960287359419591645247073360980323145113766016442839249845464871776071538949211030613025880646065142300540899574694893139874413937923859070780871887587253167792274545959562728569136357261247398433929140165815121783507002593383519718346254784655406672296053712017175099277504281336634993513819539640797576066294766267478790630980423095653909738718091988999500913056386362580131981096962149404036695363634256584572993229300661952355889458290773452411990890100905071489370570076886421492031828996486647990396508216614110725158883210015112822030648419906914341997153647543880730199109789532758678662973038787824647398830279430030942019598109797205693212536158464406275407207559301382953354236791379166630575697059715998315642821832891451358923795201308962916939801359789670756155335196864575890886496989017130474149238893596601595601768603234766180824643847641766174916065491004026859737576326195292378958055292910780180789176607393588632202226507092302104941147829142949407127432270004153364262617797332027239173198031724180352518552117041830557843554281456441913457436055531494705078849020300606148938502797188)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36602375751213969744037,2971186666981141018193452114086,1383075041854470610413843933306100850958512,162184396411408589521477348556355543219,299841055046156223384363189,41525651394203031776923215285772771499015191847083865914126207889800339663,421298987565401613404876225608063784961691437007724854065132970293,766338394106063084845640364015941631118507520783262010,696981374102595161235098221051679571747132,28272896451640923576774052818344839372639593130503327929533309507012895039,25477222166724803548076349318734145,3451281307542699024196892797318480965930814807655683450889944889532745,379621155166037741365797196,264781025523790604961161552,28272977357811006618400030583877868217916706046425154042042733306004087122,19797969284462789194645507846349141,51428246220550149435582548816180217882905849187197964217196888,299847253152257348770439514,90623137835424722608312052483243471202430517748063,1361291651836667374627295466815746541363553,122303661740750168514241605513676726632,299839284158722947706986880,3451291181373511973560813720221722108559506865815716245939801155969424,3451292826877995734982355992574445127314942922764818914206989076373925,231611567597008156406874329790539241029935769573159604858944344384197648687527,164842852076133238594807280032917725613,6277844108440216975944362578128350408449834552078284595703,299838398498834627534135800,6277844108440216975944362578197675050649815847472635552249,421298987737169835373589722879633237299494673184141717709541581311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3350874841659966756737906748538959297381147808685842845007955149027262566747201257957823740455456159114234546065492029164644019656463058913416311633695220591752856747160417413677503991191606725978602143186593504863864568789707464323005905145693500626585466018764212536945175091783016199179666828528937533400444220558180068749275142554892264536831587237104470284810274058248841191003949613530350420369740655785322719714346674279355037790110836874444812246799775417547040154088829046470642048589676184184929998329390766694740428857474724987221260424080465540045952008599544702024925417329254252610296568109807312128978471624721769101574945074031783222010920066916446939742283501206860409940512626451976846994674133162015893671859824577621980100271780506121044438543779337661072452946823488064412574108260635836379752217830828761109314523180454071326914670436437246915315977993490040892651838184848106954733714572866407091478045994758401191012912849316045392021535064169677651344000083639778929164154539835740710752930532294444945445210279760969022548895887152250782619699078264919535327016027084521315004160597365505821398647376930574387698094600198097311895337157487520701271643501773511788271306269653407815366569868731548399919171839828563805301596636873880451450086336908829998184793480357484734691949685468916203979469622511726468727971501200230964745263732862144801796080130578067873007383770927554283009962733555562807732931379881910513601181249516628425822106237578523642736792545117339821212644272524981071773125028223252321835096311938149598752195878860397555848080740593110454024036101095212760801989474123644254843478486581241940826524457878473858813082655897478523757294282137902610250085446746198156287269442838681070402459849742494161941882972289265144110434771348755030156059754190616289370799427905791147023199309992356789410556420217725217831522506802948080764088287549339770082021172645825502863023638280829439005599384831240304565724246424112305227116194322973211737145307763511308455689330388272847101813673846465206012884833925447318564937709416970884272356445122451155428603285892758334335048738558184957781595668698568264217919677358321373957664254873821725372638302507687156405363805240320779449506518877705427585193044307211353785803678074643669326058170353039346313496048854277858415866717754042539834391571067016178422937910530396670718429131240071167752238197033041785849354443143623490019284982119130659681624314634781152762374614202349448183914953028363259051185593539011322995543340344637743405726700585542228237929906886522691445135439179463891859390599319089605941679331617788119731068506295274890366434825935905075578475640869589346848209074749229458448582618405922124325910866084223305213213868119195365620683328759966423120455883844970204849493445161082825105066369667997143653306702436112337182503770126734900916999181785)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421298987540989440901634632736212002226486614396335984962835292701,27451854001304628011561,20771574454571847336573745136378410,231612230515187771038820755080142845089286308370292147645853342553928955044396,28272990837785143662742057412612391146719008547820775381050681226090488481,15543241089074207744685283198490854290457954702604096857840039982061905404356588184229,210376116743724018434482855,766338392143581173821333322514552181144294983382835934,766338392143559393091313132498880087000560851142550385,421298987540989440901679234226609063472763639727935534679501546386,3451291181373806317467655141038387927036188208133746816482546367767444,6277844125614556109335167221293411891468255211513209136025,1383072381937452170909356969264555717206943,1043088755042678689505404481027974057211962433844703072519320868959262069270194748413470745519,28052040561955580994350275498824134667830722007705077013235611634190689217,2074467659890801874198526896598601539756998,8544983083300131293844692116539754484650705072320110771901802402457328661927886294710497207264226,1043087760396302247853908717340186959277496516556506392698034102891612636021445947999514960889,22829027650032518070976643094180560372798022279185605757116992634920159963056241058815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 995605927749924633985538095223855294163016612867223401536152489845755776502118347783636966273823634504262915663102147173395221456763088067881008332875030607442893064211954011509229493248036192552625757716017498696773771946227531248520194093396560363230473807181590058210782809343799062244450475238233565498516149682339655113903018734030234687101561693897556308656319735576480190811833833538625184394208375678540182460762826697178929982800190274039934672838350601698322050534633933504541379154458521388622757362551823195056245535797495775143810453496302796528447057607044486514826353510722747193978857811969469008619155483668610434919705145411968461612540019963007364386448882371003551713916035967805791389626555927528007171021811705583557995899244629805624527739802922911608786560429651533755966426739238213574916914284519322406055426143576632726973999357899685197353577223059749338092194162626362799085447532431270995612946036019258083710635160097275038182945971617615949732953459355964694195647197207751193579331322044000040080821003289925378913834949771755903428611984099422475032277927501889793069493741282938906117700163952278576637667643655626386731473564365448571603504759440534308232492683008614952035947558255716260176926694428376852549081172624644367310297103066687661062308572209300171911754737190682569229852353787665664087231207367566815437456566662623265576474832742895240642697016015626031341400464366928866335348227780349788914889309485500881862803194930485575487541718399472855926559706179888551358221830070480613919948554443627987808511585899924329609231767113049821727101545134647602501391313048372474539435542046005145603732565286899919205042951480221850662880669260700564310854991924600529559438685199957971666317769994455608318058757010463784090718749618915858081500318150291727822056572415851115510755766682179093893486769945650423164870985895857621017064412650634426796796063697357925475241126176254941916718495973866143658750991398758310875218971960458066789989628465325284549659931492668902107518061821109776789488989036009874674836802442468283568616889747270782406496824054902811437957258543187398976901748543238025871834349340383752713496349620455694233667869848808162937426213854449480613981200252277100910830177328632415670999845854156433232142437614872651982802186216185236270441996426874166608536145202689276824953027612950413131474094150092485368745085116030652833301541962711809460568553491393085531649459918477288547453641802559251726713608502559112130671643189190945176685554291276135347680641960770267578952873420924496669943749881025320387423886020977268025264897851904143147961861121968604638110811725241129368561723200828100006124391250703575696982140462749661585933686661056118351883700605392374408334195345467103338958716850232027549111479305586187345223452995651572158343464449977631320)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [90623271808679954981699233462827919122027901265044,93547167009711839976966924238273873441224688117002,2198795515469357617215630550284,3451281305131948678805426369426860274980419083313394522648103163241741,15416473547005324375427447540622619,1383031171488562557088055237705623563314461,680641837828544597238070329682994186855710,2535534551182010465854283490592,2535609505025548430632144512289,2535592580064181918811824891173,199404807841017963975164590217865110823,2535609509748077049690008298792,51428099044096946310297026770861952638189696362089776583943466,3451281297297488173945030253591795026886304261097156917960325772059949,222469064559136349382124848,19473024821395324973414137009284412,304685907909820435555657026,93547167265608832524026379744281731020518745417027,421299992171551143947017109622846130156906395956199589218333631814,6277859094312764562161351292940167168603381099934965441865,3109852876342722333381017642315,664272391165903886100738620193052010521934,231612340943157294872964945708371383731103588042665235600870956033101631563089,304676020473101509591967059,127329805635252296531405601017247001224939131933707793663109822604334902777993455303075166,766338392143559393091313142402400401049294922896025073,307103759549054091951580660,11061953710137218834000751153584883057776567798,90620595348994348542211073638657481652266410616315,1328590646215131494267002454075956268279295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 34991379278095150190522863966968609614212333731979814707518991574920515632014851190212060213242524997701096351388568965510955238754865252446702065061701073699421509388281789708543279037630786014548568993176536084668519000346697461749567195796765283267884683386500937588567713572924881632835810189860234571943745504396531083388115320667065090047676780828850749148837331405628350531193333813664205719276523455408692865502438047439831993102041820354608341748567713383293900723882400741895504497098754020124081175831879035140999080392910963531977536367812019695544282770307618848235704053922387570281826849214964584445629761875325338431557285854287000825724125910947776908732035559583782206368348834633428891780882709738509224556161525611332672065522817728511191857190337330232707503894882310689688350656069596367146112418796371533553816530153761527764998498911457772141208145551280990885895151203471245923747107754696008407225095241770771854929731487018342251070380132207768635221649877605014421713659546534319964311862255222548062797756490924900256522436192151604194858856432597676212735750863725803259194129622418044989462320090763603949902683618024576836911449564007413124467690081360839771172383394220390597541708398426888915192582331587179466423942011537074620898463223559230300980273891368659249646584354323138556420426034808344557795992991646175277870736974220185808903842675722961114439591166436485354221218538963546826711039369486864132803014964734920323278098824628478815979049453159076252898989287274581136389610600419255987163722728415832765113090241224746424002868322493949755535039939558073272253719850648959136081398923977380695215293843663008676974357611160694376002959431716166198119375654981636555946849612237100090027911120017992572618751006506818960593480037004615632218762660012882693719983155549674204846501064480623327284915277281850263106861551847687941031652394195680273805025001203767799506996869501557734053646957541580107895950670472857887236352615663593046479095770678541000653929869885368402971575284586668470226037629022657820093987277624386096542635117182096033920314562029691533801703868702263265938991471382993611834301514144123009229119381452489077452344022904226309656027506393103557068590758828066435158577366889177833882106441955829632695872756738346447831462853405611028999890860352634746190315771455867274337438826606589569229122822932824770023412649854096871498527564105081653509459828940614992564019800200023467901910033060974516884184208218978319330570726297317424163783302686383998462054602957638972815575179287389869090559984632159011197554754337870125373174555250775361462655934770017872968649922102949125966261977357667686439334472296580373999112396134531587027489828963102615046078738685602762837274758511487141714306364742925654874736869435798259887789459044169930790314886700311330594760112927592154641)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419331910365214840938345243929887589489419802,2069076316738061162920179743891668497999389,20447154954256502023191889649477152,3451281303122761196000491437373493784552042909043439790832439105660450,28272896387460621288357927911538561411775378587504455147091875577145828905,421300394004153913106245820816082758122153734507459193494541411882,6277865080624452449337733272220956673011880385892172146291,10385831803403281015463050269533814,5567650285753093633371907756969370722036192191617906583573018858727384,309522350535479910310225881,229723357364614671102093276,93547167009711839976966936328418017706212221954031,3451292826878535281175103716709516777006429175082364089928069664188400,9220379215069962852676054311482356119547142635353688811508,1638841090027471652714579095282313921341433,373638685826165497417654114237698072654553387269389638247303136887956115826687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 455910373209150522323204653629249316834607938930005026487660237523991335169114421798810068597777162064673366818590501096566684787331982942394648834630025451781351979457758403226868871841886776025089266072375520597642353202228369649775587609746437927908524768861868253192490099902864060650912655830464038100820546049216818512185797547606405011070275849604798671474191214076420605470931039278279460098154659900083293898679848329297952616149560354295815697320555630845383077188697425789263748875226958482480251248019752506972828310923597988592273628976318244560766091855595612245309916675287344745110677796141421255688380899825281199749088977355996312922663934252140942635723439182855143080087037765066781602194245184068665947478855088987900257683370698462176176661480044632339063460954542833017807036626287503179484246916703521744329158329921398968637033538450202513683682029247889576710305887264553216822792234473996803053094202836480906414627309321319826149999256591728951426211922031736040558458407313817276311572341265198616161942610077963280231725879523691778060657454768399923080764865915113051455046302478744750136070336511411970131884648254702202390926507439147489211794493732180387418913512343615914579742674416566756378202880844966724736374332584999194520043773962770793282074610478437666678683702411182595865007154605282231451017412005393789773026422840025083875792412674784636853197227499802477125029343801638908079227488073178015443255633314173406893608048567861146460177253969361349353936538989120666423041763276315491969476249648383285416740399541938827452091220185799796093654857115754991064792448097981524191675246587550225025332487948114598267891478374641388596331410674294049268538241012446900107768982861288898975591389523380559868491232922679234803340371376219056588346883016251420666856203506358695188547299608951109819959142696269449353511116741930463674044757258642429592758845762634125830962361188331143319299875848142710114956490281663695286455161181935251976979572603484606641767754582428826965133142383779193131474407586479767769143281245258328497920995901995976975755811409215908524429492603044523036383565404959113878346934151616951696566993955560736454117228227106139606346604998857082151042080207827395904686934800981487105236411678062460216595975937739003384427812394794555499268996562300360778622965599724384147761106269055815295286465302420635547204705506393652953358441557380218709691764952688173671386812051011830456418200113336576211069939100995930404247602830952022655246136630908963764647080002910972868494997931496938373280026538166846021672044827110497774740462103584575424790404942508747422523029537470150992247675383434632682472573942240799894066103516154353857931087386984119292519813891224136585231977666660888008268351641497025834513299149215374602868809303242196225314355988868283326863388078560727503749001822058242283355467978733)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [45610191140889342946490980741906503009589036531905496825824995763888596992,51428270752460194470977273048838227309833219310167191560366082,189996297810793892605916690475224390860524330899875108201584344090455680285962362401073163,1383072378530007405852909122619987419637776,78432890234032042227297744158949943313,92815524123118845693410331850875205226235524425749,10385851610442729025953329240057879,1306799941954410540011621403673898104694808,6277844127076102348153143806225433730534634777656252147744,19064335866923518694536615877182882013045551624338090201669812482791635253716945348644,273839466412666853256309520857988278312,1350399957801177836614086026341768140073007,2535609513880147715599314495538,37191987073785223620663,51428099077034443647668245358964895199492975925258228172499050,6277859094314370253932587910681859185139035940558395385971,295006385019786137281603878,10142403245062212829662548412049739,1372183345871839990316087147386493027494224,290175994403623046076705212,51428099077032982146030914456046691514660259642238572239956458,766338394239867556036824102865155940520085161648597483,51428099077028963016528254473021631381370289863934518425463288,51428099077021655374515348037226594957010255418712931421301244,15543233678379060602284479661756681819474854234618067861789526218188401978727440755199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 58859050969882748852263000413031055902776620261434179436562122753809080188982561816153654437291195277224630529037358427601903113092420592527709073368702732120139531629676415364094325177716899578612837449144259027503740357389101248715633233424436894021501801331622725778006485560898135964744387501342400117424739801249495051919521120563633859827208231065545503948507366406859930589109608286306698220126627232632672787892774408339294653619299554652769584317753698686927005347312367905291052197563431104541527133973911412827971232899065109505719991000862653264347183705427382823031327720082365707789982055931063195607549572957947984282095880124926254606276550329586529366018419968978985623147420484302729385167034122207823059724132876381484286129963336651643625392522023351519976553456953207200164057819489004304924591562483659254120072407726501924488821640558871798455404112337230296377915334177394909503074224680577640486880776461859053172510957521009009725983006333072601138633528995444502307607469568285147374069801171902403827035317505826943637666991415976717356924188847249512388407917165592782269896303507051369611038942132532860653801865925208661838005641863016035535326218699208647806592626398429277669408169461607382604831130483068975330392391968880009231898842459671023769269255860410006924354217821121833994366944079813504423784081387117172850177193110143587341338736761389241467527595945995941094046054121168552467436807021019401484112272254044744010743326299445837976653994640777980462027396265756209069514366262406841849820519049499775088335167238601284720415103157175057005450689778869478797047068538448142544525714837892005676539568127547473741966674746757143372707472933505578318195164247067173964538988500492788995718909341039579927779922310849127049860753957428605288994057110790120447887078894556482540293523340430135158275924192154720836229099167234861572272589086224682385427251993296043203854418393727285696963332597688723328761992143109101046937667675601749187199227133080935394504176026380194861508821416092594405447607403057073685718375141197913835073807642125686153031169937891306542995951136368828955095275060523129977322607822589479217173743503539411762930169034616354786490073936199672023579192496630460318901394445093748405868527787782289806006706323947961700867699119590407678151719189735184727416746445565129425003665261561079257398769411290585629416908077664912985367946883238770466738069759126849462266825578556176675939045489259172298633777897957238802393537142455496593169450631664802451078015299568200251649824032597289838395430969393215253291765934254597951784985748667337078678551630780708391423040699160783130755299612711814853180530331397220926125054417873985476406392655673260403503661295985295514398227124334870876937511035237367876397086722864693150276201229602953963940598266825145567786117366490400104285631047967415289253803132563563482408)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547167265608832524026379744281731020518208219716,80427868042647220530197195795442477845,6277862087468117815850527774106522493398130398168998128639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18064096078453735129009902056379181262254740001211546547162642981268537355520847256578679681460233375666298792498445529768643138820065651688550856131905476929384206640357109468484645204696158014796415845256058172519015008009751809831773170651332449058102973117512759370387019499597872954487533998127228954998067468458533771712228528032411264617450666621786382270090916384250289828936750130305213562291549629246600188173653506380549463380291108152734713804950491347861131154290635516522185917921101042865103381279517261362380827365994151877654605573456342978287944442016531671338027618648649687627405127873460594211351113202558066577902418425891481015590062073286529870672942538513495566991794008644691130642110629223472668622111861426254254849697990061560057748492195092704190251987997527620374651309693053405618124996692835697068998996409460135097878423985930064104328934888050293017776944188293920265589754552451544500447394615086025019507031936973023138156975985568679187477485959244023974412116044370922900374309702324754955490714256550341931867788646810069665478755208495805833350068441794592770415708121805531463733471123781451138380949513260223957380485919531375517510861756423694848940179442547808986005153505489578686832463863282606762748847073354698135396602662204292927179868950316569490690304731041243479321018617073878501304697037208203053594537794999285999612289369865552414039588542764331315891396324028403478459437287914526835002175033215934830689966288702848660989600701237931772581431951676321205332607522146495307611035656777795629864891379174243721509953595350383877563744939951570818075135528363325916237526807479359464902107789441482963191763610806350438046592357676979014547331156785687986255485894927343062209883904060377731476678502842854599195577652853596809984448807370972936530294366840572872578140792407616481745301951216371687611888078686849656954553618961281231545410466027462556944180154419641847977259455328106266535081736248784618923817521243383285625671820728530768770617258150328144286335658925383468057832767466072036576935257710607286540935963511140326449819450873124956412534966775294598455724095613072475355155161772413469044061230327758259621947285011196310491624964841966375491055016447640277889229667379999840473787360182606703719650666380836369689044517290465748030346973394137736598032783868345645049600194809519177169005622856841861313100054768309193824303120877352312344536400472583755808961812178410645474070191194029555166103390569069636526188897204480889663856363455416881435928009457075677776579770978218493122350774371785611584275165502435806273039320767796595031510328680067891976848718777254943539956046781647616773743969775538173806345449135643040823881115000341246061803819260020169279873007105372869632763516583938772058635144335852203513480797)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419331910365214840938345243929887588952223028,167502525319324692124102191981284437303,1043085767763986813185274683533286228610476844051725165442744963190410600451876564311233211722,6277859094312764562161351292940179258747759673049938799948,274495966981184685871136544758338825549,11062106187209519214914702477360251235569380707,6277865080624898355346693847469763814468909244833884155236,3451281307542331225265988768550605626282468819048994277788834128604564,3451289535869347114898940320595850031868333854106280706859044512869784,28272896387461023120957687837424001200452762388593246271977044746662456738,6277844120132363879062777107536304455891011033279086603683,275660471771954005077700060,6277844121593865527285374304420363675393777024341428809186,6277859094314191847968340885176689008573660734134188125686,231612230569147158089435775899395910763088377319979270801894718261848645709311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12522875969634486962677498017459067127926917206094579217740883857538165657963199501456531592495321016467827350408458217513103883694002088716685754458525491570703951090659441775961673006590799740249519110085003030173706706437837918192052438757044379285818263499249446251789223552934567958258847890433512314180836977808197055551199721028950798338537870836396948708340827488856773339070439863473905577065946175600462450185924716656454684197887755412265511455923807372079891185253607578991523370285034132448458450308601186367447204925677781723701433231806081243160628814078786452323646891477562545778484112365312393322584236414329547811615289659180446902796739179915523137430311336885877995465838984175570721643621267427454678305394493454390221109373699749541810005275256595634716456327440984156516315290194705206024134766343315495328688953400109063995878278030547224284355036948577780800269633607546652066425472453094042884532617994786762358794301588099295734567591826716731047086539915626859796424524961857226941174574661364807572635922424642993918755564849966263416969711453501915999811657459523706926051526611678137454732562634645934716068355746848166116111046789232453067301652153371800618120881589888639375913888026638360582655808122866536464751401716495385122374672020784118646399610755920413123776461073610424539724722039610401854975125222123264321387241072509968020815963667269894633158453006030417763046961667720336172676990760370587888022958133203301163696068422004431483362956473982136846081389580511207256592017047808105147918261296644724618535334612969034175941678700767033374498463723065564732342047631029922261122986698707082439199204035991439434899435052148984211026114422894035531052971903745521110712223044015622818262917692877641664771188130073296416677073979248217940194913156455134414513597149879518638904925403801085784317300203327864196384453167858467266958687793118560711420260919163375797380711854047433429969676104031027632511239431292885821442130334890500027379242853994230734348023094789964148368313437327617108001659206098681029282305476102668170455809303488737690219414928297083771648835540069230564255680770149851820847623134730855054298599000633084310562063465409879073934953668550006633265800021313641033891767166973175081833043383244784279292404266067781541562034780158109462981580708373400014065176819495513562694406757653993336270143089646193655870675929422311257732916824995826731529160114674076544035959398265673597398428035937754513445357205160354459480391332475046566190680171317737791405911443211775556231732170705204719747077242778246066192722667315042739991091410423301287646720425674019858197821992745135261950806403264767265113190077528146187767189199640129906216533613331908427630930719687539636954342153699607649782424798716268804130489603201678253428596781602342803410034620)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393961414839503764762981597159410106085304]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 441 s15 11776 (Replay.Compact.unpack 441 11776 7045716414424523670724810137902305474435761492994128075909380194586730554802707940306792195137336166715144698653593835153660711659570109659935725491226883475779745704204955118132923070923198321594713138158206731618416976880295203963761251928310402105215841334789180544459060546595795200906742131862935410491788743503210776095801150903141817254110978054280045121310760933131126612095234136542275883548053957078364439745208563650060413104909579276496785523222767222720520728435392760053093810615796499562548128971321922341390661517898567316126798195204642405398360400828645640138321947284337837195225257891418443785520810936642988907300903136889991931345875884341248299032907451168624005725786349557671794499933334635087622097312092571046839047617235974714046547000169500276446181562583532217101970052417873962866501878046049349497584598517681519041612646097205753926410159118292343443501891463271661533810924944974476365679388897633117227756583092249997382202461537447860872592616904776119145176410589315111260750147831256302453247433958315718757119871673186073752684777735233999288600710454217345655087155805006135806882709033944375435292396020446857613886112975507177435056544424812606930504301442699041137922286149539968284467714921310644956552919963837131570917143004253198885976322003910129730350797520911537428252511235535759763340631539319590741175661535199838738201353679686895454899793096776312283703028298373255366055143337015339237192994490018843257065274431249112719143892975473027501795896143951553193735683109409757340819869767751469497722708594241220654223376466157578159495191294266541095629457691322722190242680950236358272077173636413237720498274224876605789843595298173425173363914662330365033989853787367378089591993778241496592053078811246888074084270587757039382803192052193891745592048424942751892861834252383526784944862365331265805115487237274367962252889952850462280120562717641539902536431762497971673983048747432357032769459123670310187307904916590773907420105809925489518506885239937983738103186549650471084723416636315227766674562023382455734930408432554243877429419137104825288075999505974148976099968722618097485822436245110370911034001770442519398883947177000915571483756931900713522499280931708850098184406141466051175714134252451906805703824974963761457509383932666365571472355427452293789260504708498122953274971272306984397375332950462554685798006406909894592747016318020607272151148126573658292015336591982653)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461824605787328254237541285588012003744206736139853137337909248 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12216
  rw [show get s16 12216 = 116244402085899461824605787328254237541285588012003744206736139853137337909248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461824605787328254237541285588012003744206736139853137337909248 : Nat).testBit i → i=55 ∨ i=112 ∨ i=153 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461824605787328254237541285588012003744206736139853137337909248 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461824605787328254237541285588012003744206736139853137337909248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461824605787328254237541285588012003744206736139853137337909248 : Nat).testBit i.val → i.val=55 ∨ i.val=112 ∨ i.val=153 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
