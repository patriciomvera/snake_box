import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 20342374440963) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 92919001391241) (leaf 7379454313395251101828)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 95118293082253) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 7600842271574514024582) (leaf 18143082831881)) (.fork (leaf 82209907429036952849072140) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525703317))) (.fork (.fork (leaf 117108525670533) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 7896026205551422750854)))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 48929945346069) (leaf 31338296188951))) (.fork (.fork (leaf 48930482233367) (leaf 48932092846103)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 120409073885339) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52229017165847) (leaf 52228882915351))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 123705863954585) (leaf 88521223381137)))) (.fork (.fork (leaf 123705863938193) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 1351717) (leaf 29139809902627))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 125905692565667) (leaf 125905692565637)))) (.fork (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (leaf 1384489))))) (.fork (.fork (.fork (leaf 26940786663461) (.fork (leaf 57727112241189) (leaf 57727649128487))) (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 129204227498147) (leaf 8633913991695749628042))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 132503030833297) (leaf 8855301943827497287824))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848)))) (.fork (.fork (leaf 9150449853405433594024) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224218816401005428890) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 68723570860085)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (.fork (leaf 68723570810909) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100905906333))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808194401697964) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (leaf 35738222010417))) (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 35738221944865) (leaf 70922862567473))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430101703)))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 69521130762156212991049862) (leaf 40136939708425))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107668906183) (leaf 74))) (.fork (.fork (leaf 202) (leaf 5302231115)) (.fork (leaf 7181279307) (leaf 6107553867)))) (.fork (.fork (leaf 7181295691) (.fork (leaf 7181393995) (leaf 7181262859))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 13758980235) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 121509793849541)) (.fork (leaf 112713566560397) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 53331750395977) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 132506252353681))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048106303450790821912) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 9150593986187843240136)))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 1843297) (leaf 53332690051105))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 8302034753247350751392) (leaf 63229100073059)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 62129454243881))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 136904835916005) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561))) (.fork (.fork (leaf 141303419347153) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16309313747))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3162383) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3326235) (leaf 3359007))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3211559) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3522871)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3277145) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3293535)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3178861) (leaf 3244397))) (.fork (.fork (leaf 3309933) (leaf 3342701)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3375473))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 9664782352))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 647179)) (.fork (leaf 1695755) (leaf 1138767)))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 100066161770526))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206)))) (.fork (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 100067638165556) (leaf 12080242740)))) (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727)))) (.fork (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 3, 15] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 38] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [38, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 53 5 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,46181904453643,81366276542476,151735020720141,81369497767950,433244361363471,362876690927632,433245435105297,50583172648980,59379265671189,59379802542102,85771840229399,94567933251608,94568470122521,376077273894938,19596021787,23354118172,27649085469,55572729887,57720410144,62015377441,62015639586,160547220000804,230921334984741,230917037920294,477242008440871,442056560644137,512430675628074,21208928299,28725121068,24430219309,28725186606,28725579823,28722958384,398961164933269543421546546,55033827380,63089512502,63086891063,34536232497912903700537,204530908565562,239715280654395,239718501879868,204529832726589,486039175204926,450852653797439,21745864769,25503961155,29798928453,21206896711,56109797449,59867893835,64162861133,55570829391,208931102888016,195736424386641,208930563919954,208932176760915,204533591281748,208931637792853,490441517404246,244119770468439,230925091967064,261713567125593,244119231500378,244120844341339,239722258862172,244120305373277,31947657310,33021399135,31408623712,33021464673,31947067490,31945494627,33020809316,33019236453,26576785510,66311589991,67385331816,65774129257,65773604970,67385397355,66311000172,66310475885,60941766766,274910391472239,266113224183920,266113223659633,266113222611058,274909317206131,274909316681844,274909315633269,257312835670134,257312834621559,257308539654264,556419732115577,547622564827258,547622564302971,556418657849468,556418657325181,538822176313470,279308438048895,266113761120384,266113760596097,266113759547522,279307900653699,279307900129412,279307899080837,261711418069126,261707123101831,560817778692232,279309511921801,274910928015498,274910927491211,274910926442636,279308974526605,279308974002318,279308972953743,270508584964240,270504289996945,560818852565138,556420268658835,556420268134548,556420267085973,560818314645654,30507002302834934255472677865918617,379611858025047785011482779,25962752060549764190518612958613661,3723878398533908715133967536290,35421856170492501987492,290175846307156131593326758,33945864616760112255145,35421892403824187412652,26861702229152078008494,374793864665728548109258930,295012731564574974149791924,196734912055399041382967610202922291382,25962752021863400147132925538177207,3169281252668854065077653868730,25962752079892577304352679485509820,30506011840789485172599468301488317,311907879299243541086212287,23909610725211147210944,2416152770,4026765508,6174249157,10469216454,36780085448,38390698186,40538181836,4026896590,7248122064,11543089362,37853958356,38390829270,41612054744,45907022042,120960507810011,129756600832220,116561923903709,116561923379422,129757137703135,120959970414816,129756063437025,129756062912738,31289353326164871090405,33650536567599693697254,394124871286943072905269479,33945864629959086248168,472847183614185,481643276636394,481642737668332,235322603573485,508035851194606,516831944216815,25962752060549764190503219527389425,25962752060549764262585005237047539,25962752079897299832976133247766773,101210296567,696978715159895089184689961613275071385849,110874169594,86178107643,220047817025446136090661116,379619974628471217820340478,3109892780192054758674024435967,111947714816,86177911042,110337102083,111947911428,110876397829,696975387951878086046353748768247048573191,139587144321126226558567657786004550357399794487561,3733767402735228284338795843850,28558900489821163078034899138744587,27599554015103870439693,461828554846805744978694415,461828554846755158853521681,473913975381508598435877138,494455678061052546466844948,113021456662,116243075352,3733781910583041524623104545050,301056917940763964056211740,3793203039553154290014651683101,461828554846805749273661729,295010370147117758516138275,85080409585223917500413821525277937956,278084965896596592349352230,291386101679666085457367336,85080896343200216257398988732896514349,116242747697,30830500685095895032031022117589299,113023684916,110874038581,101210362166,30550979072081988686137,1709784646780773366659653855012440492937531,102284431676,3773395991840173693419877044541,696981374102783336584288512231770890441022,113021522242,110337495363,696979375635865440794415236090395668844869,478750269027835068952154438,484784271504135513069195592,3819501137640591690,3070237586602510439716137668939,3783299521305122794240196153677,470287788290532664729211217,470277161668759962972721491,67797605706495997883648211980384342359,3070244840157428127491185906008,461828407236833154376339803,10304702164991478401066422056653150,3050424501049752422387882791263,111950074208,3793203041324257920268678074722,25151356591633120091278263918104935,3783299521305122734857978089832,25151445801896717317554086385226091,82956292460,83493556589,9817300338970708342938067867996528,102820974962,3080149578991026791500423827827,267199467422737639361155445,3723878399419406515654096589174,10385831768338971542009828030419320,46773449806549502104435078530350984275945695023485,3050428136091370625695795515774,114094805375,101209903488,696981374102783336584288512231770889916802,37192671561568915329412,696981371668389068341547113952125842887046,3763492480381408740881655828871,302266581756288516842918280,37192960000856571285899,37488324078818037895568,307100217846256132972482962,37193104116044647141783,555392668548685884668290331002590109766041,3525793483219698919142050632090,101212262811,25151356598886822673028004585443740,3723878398533908730519077163422,250271259014906885795516832,25151356598886822673028006196384161,57159562523592106204728568221783953829,3179170265135377921183987667366,86177976743,301058836456188620449812905,84416119848346442007584596206913098158,24989077542822864908519858592584113,70456386216624323759461067773664432565,30506011840789780536712606355067318,372358007887384040822149560,43204940494870398008804077117526118842,115170382267,37339939401337136353724,461828554846790351815905726,3050356800613450062417428124095,59818018515166774244110451217749119427,24177890131257704209623073411109317,30992789678531565930422283925426630,101210493383,30506011840789780536677421177147849,479948568225676996370371019,4288379048182891887777912721868,3733781910583041524623105069517,30506011848043778176238361639555534,250273620792726850219020752,361473837903443337249165778,70452816175774495827795735522111001043,250275687080264684822008279,101210690008,479958604479581744309408235,70457359891139638563532955323616924142,110873776623,696975387951878086046353748768250269405680,631607277945756658586032111525664624611826,30551213318640804172275,30550925022289658909172,2050237872838043883944055116278,9318512851790385197193255487534290061246192935533853446647,619629931751758856340634764123128889205779478714257919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13883856965443254681450902088257863073895369067416769392491145811843781596661371148877026932982544450148146982900392409339766174186565160393405934005836340560692863509739691489077355001974022368825608136618583721674673234761695301224905671655575533774926392877302159632790169654858026834563729338478074907607666934746381283737411787913819544837340397419455639552382160213253028273213372131897328416785443471882572325947815928495494954349201879431599075631107679951860448910117974343447802071940888399701385056975137353041184536297731572163812005607242364671367786514734604820759493083315774899896478094098223477213219253882924652753689361900213892246699483930820946201610113858359934618640506912678379985036638494556630571907933289919100067365377370805451935530027984191757115443702844370908239301680361512214951178914084860825573597683971165995846041153281684259125224020734507170926017473223190886427787617010624106873131793340957108909339658127739217439320906649397333539896077732634835805063799369737974712240978207450016289359014931036985414427419900067349692352552118511213719044788008132418332805422208814389669172465876041296043615044161098737757055393916355240732355196775616650235730457272030528614568769072204690833473473586570922932618654947066224451633293140121160664779453973145481459958689275097889175954063690125333237666393577024783561109744343063932203597535311434527894697385398122889327870167561298413773024752399684075307861225630473909377692719022554970431428095743525259916421069006270438948648183977557046411940321974036585916735071091148165440475884381582265442522457468898371217908609207146802284661807264521470391526258100787541520406182763347024219828329727534632999660751154855637639363630196661339668740723390983016058913833626178001897065300405702235154619893015208785930098592039200659800869379056561520697706093712946774859060343616119326524950370131647963633355110758445697674029374179518133553274382140074051351593779203308169267836207975818524841941780314794021507201594083536690599337947237938903634707017670577152106201673897943615002710545580034251837745345944097408193349466128688622846906193721171412054017747746684289822997925330665231231064069231502220480523995791529011736570194879150594858148467849713992714449891714367025930384817623408610897535822327376405300146020441148247046752140875471040229991505143591791166610380376664117320886247469685479065428879613651349732939355619190908191947840809618468286775638994985229754950556601163692856945918744527395529364044384392214501203679279237029927008223171625807572780691117850570243923458950137991906081091577485689356698064774830572827506935455463802772523474491956004136248860897810047122858312344954029549728427881465391465779728429295759957120670093996861971443635623713557138261679841025300860658087610989529086647452070152585293546551707889712574114681555235699152455540111226641775414643357840143227580107985093987154644050827585052944135597819818436217615073877660697894016151758150988657948770254800253545568636924913800778844125975789729173538397759507883030231948293044343473890729473081343044743861354039254155884516077532664385876718154005525563325309599185749214821713583025310506759715816414519384235483615064449294748965400623950956249372371046830635743283891035704052233031519598196009814221808531310002767501916546736706761673534922179862327594411989203566958344948170977530684295227257605980563193524271501518237438293778752939054099972052016446794045522701417783664084892438614359773250052251410616821956012858488517582503778414338208608215140588459635716289114797801600352285366075989256561713919339910962541928742661663169540247135222112597443121636090336959774394279488126714772696044602818566093170797726223733424179558016319791919422075951361633331791819019679303643523163360941527823312860473091794869425840366392648769520160314934114821320557217508254813544446498622154173282406379549508122304770246750713813507296461835633806886457510541102249385641556845340421513818790396555023159331906286862207196990807035735562652388096263986181510934187383998733763260694092726786985033730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [571733533401487125740041675792066562626111,3733781910583005487027845075642,3119763659362643182769737044691,1938453072505124126963317885607733932200660,696982703574227489305465605738508566008535,461828407164757958756635358,30506011848043778176258149627237087,3783299521304960605267365434081,25151445798269497118827035401425635,114097165028,696978715322273227601225813210044405650149,691534197451419366315262964140858274222823,3723878398533908723922275439337,3723878398533908688737902826219,25151356598886822673028008880935660,25151356598887265412911171535934189,116242879214,3070244839271966393151471260401,3763492480676610742045980365554,3783299521305122776637540635383,3783299521305122741453168022264,84567298809,25962752021863695313052498836361979,28883270503974387380156560709915389,25962752060549764298616000473764667,1742383307769751124900803843465589911458622,253892933046530587658666959617190630207,102821303104,696982703330828645146361929322973008728900,3763492480381300654491941311303,30506011840789780536712618435154760,162184964378319173067663356096038966089,113021064010,3763492480381408776077034001228,374776154674522877107835726,3070166259093691429063660081999,3109852885197285618142229107536,170826244177490926674132258252821664593,4209121870120538982411681272658,3050424501787622185336264856403,3723878398533818651929728488358,1399378682643839736041360634619152154530729,114094019544,110873252825,10304662483201962970547870919431131,25962752060549764298607203038303196,1399378682643839736039884030388931721991136,3793203032468739777818263032822,696982702843971547809695795325185538790391,461828554846790343225611256,696967412583903376551116235834102146798586,3723878399419406482655862363131,25151356598887265412911167240442876,29856974723800044570495402229896189,372366714822651027402134526,93910713752491109706365066097754671601311303373823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1483247096127919196855247984501632785676425231499767888867697299904651152559785061481356362469405910314405629985053135028674939459172862303165792691442795761939423963938453686647893379350816529375872388344401583635919140174039627932045715253204163639334300278231492001554593807333828498914976278729400167270700661397517391511838365577654386158406039527170488791790855867345376609608779719536443054865777214059231346310380522062977614906052288622024417122025251732229005500632696553204355270933440932608110120405600375600638516537851291283765078133180186241974678643936044001097868100151224598221977447017409691544594536881920350189807992501590578022901611548276852933498134142676550999791063973570785515873725063497784777603921439102755033160294191383343725568603636815476679384702229009084329711911321439612473744405449401767546532515108919077159258230207254183804255788998678774843771304728415151067623756439809561808036407267546059801708460920682717770615234210013626309199598967094108101149253570748276421840338147088913526822560421474961128384346475722052463052075921625263963223956061319272003695514848280863021342011144359400758580776212675899891015322172153512726522548159279892319867759225165022288053945857200171586307368400749323667438047004076360448167658457338434589105906367185690333330431338306050123977700227648355414955800589221665198873821490335540102489630988622537992961815720714082169091380556198651416923752285453293072002607317315179284081099871004390669233108730715761105910492689573606765349297201734787835394563963165593693655049698869212482225623019656316613339708847452918050350168686159471489998742150266907667157443349142986591029674258196267428434958907799713140396350151171599670729124422098851437051898409551637581534549775236449905372353579604608619473249901699022168053332769054243843273518161937408084439776331882610951673049977992866378738182772324628001786275832305534356872996663142356398721638382811571776475626792078013343977223870296043189682415185310312740037315944140628498358603687185174889889788136701760554899359079583066459589981581911046776669608858406530693997236911941790133714090295556185152116315123656468490233966289598288060698193732058722973646381694901707404158955473830609404177225088298716419243055640753558914997530500192361652014075889314335708810415957466037219541161033655437324237229661707997819972110009159258515419325954836049325596243900976131106829655260841655109849746451913316860942892063872699654325044693039578093249965902798813241907643031973725647056079325990191493865811408857648312525459294769991049528704925960954174744516203914503753272170386032351392221242166818420056100469515260926142016746201298122595824015443294015515558608160051215305895734045562076105575460938193650441120481561937674115314526891994809657831257565330615079912121861447641940230703155112906214531061247418402318925713420918536579701280842654563406128631731277477573601293218491330724779923238842689512926767274839742216807185781907768108060134141084921)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840787714231125196656088065,3080149569840360739476367479813,85080896313544063617944993504364598278,305895129976429694563030036,305893801864919384413312053,422945697718697604309920211157348524680434730833655360796405044280,34831632655246777521210,3050424501049698372594478257212,111949288509,3070233959382329738058779628606,3624823851101936661010415195199,696981374102783355927101626065837685216321,83086648750900355681845256572353123395,374784271350003903954097221,2347400303698572666690706478151,489630011036498777707058249,3723878399124258614864468776014,3783299521305122770042350179407,70456386216624325530816945786311742547,32470161148251430589529,99063207002,25962752021863695096846731642180699,30992789678531565876407676504609884,84415795448678549124518348053125010526,454574999821002989960434784,379620269776376397172642913,1747775316915505365225059051482657567085672,36602447773617727247466,3783299521304906568672933287019,26043881735241000870702729293337714,116241962100,114096772215,23909826915584906826873,4576057476125529211,33649779844097590301821,35420667275173707650175,36601258895891119215745,26861378024972473799811,37487062721259958670469,220050178208687569570337926,33059484033738884519048,3783299521305050712447506158731,83086648750900355681845256565642007693,37191554706249824998543,102822352017,270826244341085788651361426,37486702611429177889940,470287197922664710911759510,459410703171527897864082584,25962752021863695313052498836493465,85080896402675740690495679971961869467,30506011840789780536690616122512540,30507259758095331026126583596061853,85080896402675740690495677771059336350,374785156793719442012574880,468280382616925646485327670351186534470818,6302310167971042274831237546297130967562790164091131696292,51628990831543750125608417559830821890749471335072552923206821,51628524905002994255499890943193698497169321100340501341836454,51628990822559899516333866924571524940971043067950812569572520,3763492480381408751883483223210,34535655966782998516908,31584104822205691008174,360275537912893099765470383,340930363327552033328272560,442483380261475680100226225,336094069753274360757032114,355439244482743809409619124,423138205676134613663028405,454574999821002981101966518,374785746963422407639733431,1257898213499540007081870234808,1198400920284492276967687263417,3070244848864345375677988148410,1267801729533547841065361478843,3723878398533908715125376586940,1257893369531489613829794567357,3783298311641415378067088446654,67796956609947007405797159546214552767,493256788495342665231176896,493257378863210619048629441,113023030466,104430277827,105504937156,475112864947218479671547078,475123491568991181428036808,106578023625,106580186314,484794307758040261008233676,108725638349,108727866574,489630601404366731524510928,109799249106,109798986963,109799904468,6302322142054135332880434634072097700914804396421708813525,6302322142054135332880434634072097699734212775704297510102,6302322142054135332880434634072097697668177439448827729111,6302322142054135332880434634072104954764869989376109876440,6302322142054135332880434634072097698848769060166239032537,6302322142054135332880434634072097687633040543973619504347,6302322142054135332880434634072097689699183999606301431004,6302322142054135332880434634072097687633040548372472435933,51628623017644145970496401720501050165521311970747146686469342,51629113434176155174453211450436617488881592635565676113990879,51628622987707476646956520522318624352595893599725717635470560,6302322142054135332880434634072097687633040561566611969249,51628623005671524557481645014576464015908931177915388588758242,51628770155175001215348939180702535819622396002666051517322467,51628966314604232049122809049122011059199079792894408429704420,6302322142054135332880434634072115835097246521038682232038,51628622987707476646956520522318624362267300156642751033382119,30255578934535570724072,34682797512225863111913,4863988760683451628,4863988756925355247,93910044675688645365388578425423341977967070057714,36602663928806581245171,422944893955448308706315562046292394342413139298928086670430737655,454574852247070182097589497,423138205676125801732084986,1198451700629332496592531133694,37487062721259959588098,6302196416374713408172750872726430590829167964017237726470,3723878398533530386369204688135,3070237586602510439716138194184,285340734711818994744169737,302264663006639271734514956,2525695107773648276458404779277,28383135627484355588541787060276570105408512839863477368336006785052185873,696978715322273227600782983254887592301843,35569592490168375710997,94230648086,3464741532812668767936518319765143078544891145246266746959113726760216,63810651965122397204138449283530167580,2179039251643550627919248626973,85080409258360599022162506002838885662,383169562539996314090547665756871221550233069853807924,290175256011325970941252918,696981374102783355927101626065837685740855,277154422952952319775224271699651990843,10170294133399294109311005329875657360950990169,25151386309447765522154606459917658,696978715322273223973710376501422668944732,443691420259010822885676381,102285612382,25151356591633120091309052928169311,277153449228916991009379161167478527329,2416730997464582686614689027426,2228558059927122110506181629284,3842681951956134581177951196518,4159633292952730481638818846055,2387020430027524740010880669032,51627593042941652239751175149374939288112088119414076176897387,277153449228916991009307096971806905712,3060328028448395935792596391282,307100218566825491315856756,3109858921414632362678089487733,304674986644565520563869046,304674690433802034132424055,26043881727984345999176293940335997,19148892559436573398894741836928382,317309547632615659758158690172641915485339541842367875,3050424501049698372588841571717,26043881727981984815934859117729163,14006065884959771518190459368947668716462085517,2753286254460964184187057280399,4040787420632753455921579234705,1125473186273193690495435806302118689965776031868654997,117291216067217618419757989511375169434893341103529,10304662541231287863867394925827501,3464767861488580067527159590538881386861829834421691353581291885073838,114321883712410851132480703173998286257,2337507670653596706381431477683,631633201055779883844005971854961755231669,29694556988227655855195027222861259,680639844067660772995213827211660831626700,947429195426357972899016057920064030119374,36455018197933184128464,76332696027358731559641257202510552594109107528916596548769235,25962752096817538851017280992875989,277154422952952319775224271699652515305,297428959638095568348845552,696982703574217583366856150860193460917745,46773628212527706754082531005969578700744889144819,29518339723916216669684,24989077512599129068293971209983477,555397985947615214664174516283795818288630,85080409585228759254296400410623383035,295010370201167567220512252,696979375635865440794415236090394057905662,577180709728580137612642732609741208557055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5390243832335466245509249453122584277465916798023925002290893340838842482203491103494815661416668471497982971617392550952885698303735433196541141065710364650843550107699252121408531162684787922402842944545473058561352392821269818440700778297929840395056662966071621985990912895836239872006640351297375662730961275359474568814000157023220974381273713207794408938066968698999370498700046485802600286225769974434831648794571245848500587520265038379121891193940297015693389631993125444900099861990513479316605027274010894425566591634076110272665828458671773394479688251578867326832360710237301775811748293819367316515802370452309700643853437256102684529222245998931392554610776383117419087416921987734164655530113063119414447186562947758277737442765404410460766190820347623052501844634836898139849081972017329198838238491393804329796890178653741451634382187316376493566515894021800252172214690086583405852779773848054786429790653324360185342972608296333877347501364701086964762941525156340546261718216081862308541352545062411845017723069186668969214325399994339045242249917691428359452156584801684247854586427139684829626858875163553525807333342349322747037035773153190999513434278580524681022190104487939751518753972408465258494695111860538278097989716051810177485923220329024894454511241307584675373003853451981388672658046077583002768414060677050111560680204011387186175575869682732032824321246147275583561463578357822488582741135699193320049636691016365374166091291253845811565811713632554236201689427536404891478684482056382133655153744610701753875937711446202092903514152081824605220524169722044775495595871113660613090421735457465544274860588422043132078205572856404375196268719595424067439405830162507812576353586248268595186085632494053389614097300651092481659589677373075752245514252979317683192241906823593423607353542054381148509498971112958753612546974241400565395786557486572337742369442239143347345016873411447822735579687346338757906524669613923431631257269071569912451317181930157602269730140566870773605891240088563410119924498748583677652130721365543831677740949428237908076258347116319971511460355508899849708426763944423176396702230080878566914189212114725327904251622617606399419770082788298547026655105974969803950288269122206469951408065112265020121547572870520751597498239708725208636268957064086679207953051619791876187124365464345982435443423060245732281077662339971955479350684446015842969529823006704448563123604567362937867068597703608636962171274629083717102023938516450901853003100792185215671668708146669029830528143773992722284636725672212249076284505112683164250115287011448689895245519797569863033811720307933413906168359017218903457937567575205567798703925126335341578093355040232662740580509283067291629046681796619771101436046586860373611095506215422823680810842787226660977673099347072860394348917341683046334535561838232776182823889368459821850003536333975177039286251478951285525663222805166872976590434850376277571513338060006263114201157153680642216878012724054471319840373571298893735739854667230559098639643796099807141479837288435795972866947067696745752730114927598734715138586279934323221782536791444794084430586526668454799625041113682590381930404240471223660749394865536144681442267898238986356282577592642254171010295815154557042059991049154487638854718745088374760403221822778353311006543183727894415481526596639767344931550166481688680295322986527336377578102466449534882893465101018087790006767032268149811501057783950003836891653100990063623402602436930759584674699746806845331347853750688107500900631633752339928869833325967857842519078074068010715513097118646031907197571828926)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [13955308070362652726132898336478727,3109856503562993133419739551262,1747811206639388179090441706963499981149756,3783299521305176813237878625873,5397395620408969733193057233077596967095441003,1747775316915128980677936634074284507207292,25680714168521618855553,25714074064434744971474952225306577451899612429104711260411527,1862070986719092325309359888011,4209150892753006033583738459788,28383162633512784452424009375577810297822312902627189137855083613240202893,67797605706495997293460516603259197073,3819492341547701907,461828554846816746537981589,3060338901991577922423774582423,3050424501049752422387882268312,29856964820279730287453196325000858,6302196416374713408172750872726430590829167977211377260191,454574999820996384031807138,102820189859,461828407020607583086941860,25962752060549764298589608973473445,206039913258080851337445453150632973990,3050424501049698372587767830185,18243686561005654557808087485114705637470836398,24989077562165678022353925388408495,23204334450932379557535878146889393,658861770069454310715328574237959507875508,374785156793719442013099706,3070240004454149668973682398907,3723877189608053051911195858624,36602664199287515420354,290175846811524091260212932,85080895838114635599865756829499791046,232514868293735082921870281018757091127682231057159471090254836108073178011340,374183153098463745821511475211967241250153042697918160,295010812923025336249751249,3109856504005751019983640270546,454574557099165003281635030,3050435381382074904257051629271,3050435381382074908655903446744,5709649609331364317484795047654022818803422939,3070233959825051595825124316892,217632326569434120623265501,3763492480381156539303864473310,3179178727911263133164805330656,25151356602513600131871896405055201,44214974365898902536844484252674918008472383723235,17039446328262478808116511819330506884757198564,4120019202840080170391631828711,3050387024349290319090063021800,3070244839271966386558696986348,28558890586300848794977315641628397,2466271568626570575564973414128,2505891698054683772647979489010,302264220284781517201020659,37488107906035924113149,422944692401553943116836124453325889914595511349847850889856194307,2248773312146818621128288048869790425093901,2505799807147490068256904484625,13827159004460654736820486876101890863656539923,3070232750013770233668269217557,2337443590648406740186889230102,30994037658708343454258576972453657,74445774203715786664649797383481399067,383170293290662524400346080925110632539191517112375091,3723878398533872664338930374454,2268154009510857614275298367288,310731423983107889223964473,25962752021863400147132925269546810,3070196483124643542324197758780,25962128094038823589387852846208829,10385792160306032874741118528526146,5709606068474520408701089974772320432886519619,478752777568851908727478085,162184964348604985494857252019271505734,3723878398533602450560311924551,33832128924828120125821589575046985,3644650234838800546445638768460,6302379024063235660954736851036708213547236325375167731534,36601078573765005842256,3723878398533818590357076350802,36602663981589582616406,25962752021863400093087526690985815,3882326258719940343936451811161,270824768637645866464057178,37488324131594596030302,3549205980934084448,51652612997558112589665,6302379018949095109120614109888931981497140735075268466531,442483380261466868974720868,459410703171527889005483879,372367600176287969400625000,454574999820965605759784809,2951402603913293970901254084458,3525789856442185959491767670635,1257898209219372883058202285945,3464762924773918239752462508681521353143765107441217615849476597258106,2545494897356216012100217345917,24015492193048044501874462109603710,10304702129925102784113584255571839,8600633083084024112648552952436608,7789386226204146541703005213366145,10385792185696870026159227760056194,33832327020622881016240913838643075,33832128924828120053757393903425412,20608176124192823071773857920718725,9087618921352024811390322480584582,10385792185695836269885367168309128,84415876746671973370733302711711668105,85080409565416877166995646704291878794,77103662238254380351997456043677521803,115652977957319088488649421132820256652,80427868191265308566993721445680715662,85080409565427757499354152972433266575,84416120006802767036113277992681084816,84416120145504035689041153405901117340,57163132643667681455728475384666265501,85080896343200216404954926920842090398,232516304045706362971893242559804066873402862221245790705647897359742739453855,59819560017913150879960194246011721634,1241490983080968519200789682732888321464227,696982702843496172789390761326740383602597,2227044420476902056935878351458190743508902,14317775398827192630992840816747663542198671271,5575817938813371564616359048522071755047770024,5575801602602520441315007444661238847437477801,46773628239745643809881306854939173011306607482794,128617809089700860333219428829049656055407378110383,1248192555934793988723529972610682611881254232887859120,307103759765233473282512817,37045548195469024040883,85077488393296385530404268844738582453,26861594155955160848311,36601619005720289908665,217632031421548735164192698,37488324114002409985987,26861702106004627691461,37488252056408372058054,461847149182795861154797512,51628500415006259666090751385094542786270229897543523167934409,696982698705854903083654755735878830331850,3279016368751089612,3070244840157428127491186431949,290167580598400093340866510,83086161893841705527436692252888700879,307104350925728376260302801,3109858921414632362679431141330,3783299521305050677263940294611,272040926085408733606451156,10304702164991035156725125017769941,3464769506792147506614045254975457703302679344985376501473054796584921,6302379024063235660954736851036708224762964823974794794971,139587679539010991618061380283449617961382667720670,10385851542738602978499239236573174,305894244640800547561445368,19797890041790804217986280237176827,25962752021863695295038106232690684,379621450422038109479049215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 77651672035653059962496459878956465466863367180702085130503703467365342705835686635518424450912026465396629150342915723288157622916495924369206409560341405273674044221061350168093060869682399834981758553335357130057748000368724671187992282731162006482328992710066817216147751173942925232152130947306672299533204282533824095773494643978247793988820276488066005677294298260555767496465232935518144105045771389131767494683392839437985605614894262725882121241438423347698369595473901299421419923046633997136333914051060267252956295945568555386454876870121956083034501073964986338261970579951938111260651785824798366024886241697327301995547262287660799911599845258312168340546803629150114243065694159590893010740250809762015534061119260341473231873572773934681272664265748502970657637257850401341690154551405136892741612055400523165823834285089999458985379822668270122895972938499064818235953727452615189514436307672845460587406320506142884598512385032080104454770530057898362970018491264900617425440897891740625159674566625384487107489214100195926927630049012295085942155761072749486342502937693333220107599726211098996108962878431689192045745189364589457353020156464710330116073490649955008708900362420704429661827569333958082490806205044876479443266038948560220756153874364072805450228112412679084737849840586396174895182288821635726731945497716045929174377406620075531812634674817245476534798234634813858693416708552212658499187515017486632227057593793825464898711513312107175809947860553693444487278558637539809163321526304035286464858899246145977536221169372783156413981241026771581223012022168126049121665241312393900313913545617987537782772998746453680876613167756969490303700392429834377135451997074774358784330990989699801207979388451618165482571617108092315209560108080386068751255162755106186278429816136130598920239184237927211822254967360311288670289238966275940141476078093274322449245528287557776844251523952004707572275783366496851382198402961814577446380324003256747317206544638177398745907550494382373928654789140261256718361425559599019422990798663184638072751012462617044002522257132850176455256705303472328146121394132151211916042777889574693380360973287868141700840616532000941096229335434825504839781183207219343043326168963979103223408033757619602728415789359708770965100475047424747523178191702162760076127758866184569650260315180089685886202292688888304808753377397374303044477682795144631629369004443816097948614874971889434366388975984060502132277827680455370139168185295205557365463245873630468367901276980403080186582255951648022148540384991189468421909470860096062027865342180184893144687297296142035402391449254156588236487929767620105248350394470445506522532361877464208644567757205907510820396242645777051064465885794142213072484908728973810471259690388896997838858394772860536075315904747292206412403030221247865804526018057599661977749686247735415402133685904883462346393929649277372142856063169592562997972589232678814202078378187260499281733009554459824380214794290939240449990582747263763977339571584070682005875608517238466177714510046182683473362701482732423002991888184912372814903933191351647438295956923912902337064210619545575965659101256450548827911677340481222173675002426461231923920589208256219230245546759861946309365484408505864000099181904156884570755971378021790268605563435236181030112801099798132412188943075479195988049280527381920788589423076521159864926947841770566607040048868199354546503509307088719236732220235961536517647711724065773151446423197515327436576919149625584)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307102578525087812459993089,35130401162714250326662263813969922,17201266186720526109506817352964099,3070233967941727076852239112196,374785747035486605189781510,10385851610443466391306522017339402,461828554846755158048348172,63079919600645620181841024996126413086758209056459001547593747,2525695107773648283055474546708,960849276335010646989219394831348487276977704111642652,2505855422014891020492617422887,85080896392775852466423853477723969580,36601583168240442185775,3783298310312817347042902775860,308308849382854663074551865,217632032502421442363004986,379621450331966117467985979,2505885649293406934004113479740,3060341318957683344359503992893,5983569059884847802047360985423009488280213010610709403712,305892916078840100493891650,3464762924773967288589236276886056349692073529543936288267436016572483,85080409416844729344488270072202434630,468285033373239776586210792628156408993864,631635859755516942799583328910709858900041,383169560621908991149091840032848311675872798493055051,25962752096817538851017276697385036,3050424501787622185336264333390,10705403167687673504100085340614605458524215375,51629088923226966844720213973170533626212571495357118774810705,36601582976923270944853,37488252021223999969372,2387033729982662174168150743134,25680461966938727553120,20852704106288622800992744394594401,249914985735011543939480790806956742755,290169058301530614695237733,307094019776339935257139305,307088411101351451642337386,307100807313368986607196267,307103760629918017554520173,22433835009961551173743,35420883269812655265905,290175847388020042164213875,117296211994969969317821225116894484746421561596026,11330128952832094961913894713019626852692826239,217627899350876224223713408,6302379017852611927635149489857859893499204168192846239873,116070898748993955215153283,84416119580945347859700568580132837509,3070240004454149668969386907782,46773717464511158394721261399979636542615818279055,51629088851381738159963225874535484462468914834891739965462672,2505799807147490066057612794002,85078462147038648756967722251363063957,25962752060549764262578407898847382,3793203037191682791815397775511,10304424798714567805537474441615512,8118418683455551148594842659000388685638146202,3050356800613450073411470661788,3050424501049698372592063322270,760344773438183595745908884616956229517231851616344229,3080149578991026780494838077607,74445774203719413442108641271005517994,279811905220486822755186775288039217324,1693330138695022187753662765638481763604663,3842681952546502449131768649912,85080896392756504340539633194451147068,3723878398533368230394339826039,305895130102515090966092153,302264220266753909519620474,1399362067131573706080665636147986388326779,66504034169972064027454395122262738539460646869372,3050387024349290323488914839933,24015492190628864643013307981306239,220051063652398709582240128,2179001770811017847712174938497,291384329783294536016402820,10304583293725960377582953639680391,3486306342124979222029353884040,25962752060549764298607201159256457,2505855422015125207673240852874,11748975824580599207723645970305789782208469991946461427835548537757483269584689889508282075322767,3070244840157428127488770414992,11330085364787170335795034347790370759742101907,422942883836043569089471713240601270768171376389859670665469401497,361482102261000729298278811,11062476451650902295814219529555157485029202341,528258591670106656568987474753404215817306610194729067893128206780,232516745811412198564074489126641350749091294962379909318720588469690361485777,3050406367162404153156858845650,11330085366116885634309104661515531730801695193,383170292933779820497694561782765244086701916571965933,5787361725185606078843467895910578421168762485803490744819,112925397024804224071610078804704346157311462917352643458205787831842212679146423938950898794630519295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6036211021028313918684033159608170889254108760625441882140110872235254872952253973538915569790008218875709618185710748932298164336917939824642423421183462774603150815626138794513848466228931659369844711109108144044712637790927786820420795722637965962280914717130751991856337369955997960571166318306081660966299808266193825164410783097731443866786297911359293180317424214553884571614335657865387750425725456845282207302933255206075415233402429641229494194929705803153598792231869079743807353519513605109781107667772681836724237558310600684655176234565719810974787720869113842737174120028674222466274186393991004819513299798168953366902144175404298249258316120675606109668743299451995994053136916094229374424171571570777504536967160029486436019937372457044995533515120717405085751514011671910846182595298631970585003401037399538666860856310696887488193921027940768137430679549639444137899966993352536643260747301549656831315982314372427925831222566180342716743716779565669519854728678636166781112809508249202846177194870548763913629880234108885613415464925563136838409301467824558955893749882269228987061827243587018958753969653011337266079613531133799534396567958719723281835247632613407404992703689384119191895839635337248030020308612917159525947165662689997382037264681052725239942547528967361315258589143106020292215303400877390631146874865639184835631555559524995654422972998850089455962493918678675082267255764307866191521407375542944072515924237588421823774120749659010516634704833365764265766604943976881820653126064904397190742347564059670957060307271456161963202319705357157675722342471636411407226294533797996128412106700398406916666919609502011121354062723327759799010420917084611621622165495523489868730848216476334808878127672800157545809333912309687753088643329857062664309099597533691851821975392076767704805311618754835048536620275142042157043411351877120019470491251161780632542304390839693790563775674140481243568622622322908355367677291009289456565632873453303338998704287398649709438895452904193470756114400447938798625146314447813468113098169409371240486498229650955012089226144979980949784728474158112869493175819465850449532420420824472513223950379130899897989767888267099032702684353992644969286162807603669851662474830109340441025175957913413698862765101159904114975914297079109049724776815660738252950915750939764613132356537960829863160229693474837930289116317116606997577146120658045077972114766002362061504412535724551509628214926594287298652520298541666120599546603186942414821052876912620253857380003781713114450225126003617752847257831996696494736777568399881154532235253718247329987925689460038286100548588887368935082425988079283506947252418930034615960955799997653661660851009818393303353714471256939624217410493201622655404116479843081782994519599491092563398985888003980736677782045933287284170474171187026504520303757911706941496680913938248241976823615819346021500392985673184861810084164119366729973114153450456943552375703572360012806737142897894785383085948838509792073159138945740433847701292906653882294269162580822799023771898083001916703106587952482326216308508244695806176890706030402955813446424761730280743892551991457831863616999547560219603408233432222)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629088932213009661849270565745889833467116805377720289893112,29856974723800339592247008747100942,275661946304400851691805455,3050406367162458202950262364945,3723878398533872686337485445907,3070237586159788581946303748884,691528879971449522330355999681588249729814,1916655063575693999298098441904903649041176,3644650234838854613822638234394,422931233486164868956489090696492586571635291439891575055080102683,3109815400085126236027799542556,46407717307605908107804995187948182017136026065694,5665004554150949560382062998884515370742192927,374793864827864733374978849,37931064005960353717026,45749042318667342388004,3464762924773918203834232894227918509640455737397667054030364437945126,3525789855851890215112350800681,1904712945531636343778857676815703396088384087103242894992337924747311317269027658,3783299521305122741461758974796,57163700362944308665308934644844141389,3464652664718662606491558630985667269194836307475591945018186662026062,85080896402679366139698865363563617103,2466271568626570575566047320912,3050356800613450073412544404305,25070177490018751505058565048179541,22828264196597848219647456463916634697501886757118409651463269034559392958900680661846,25962128094038823589385652212341728,51629088920224311284798076933601963765074696018908336778157026,51629088920236369119331853876796243550565356530052267083340771,3723878398533530359980925164516,991021893297818246748476005014207899081701,1303830852286840530239861124152341010029010036202141352977498003460775438377365782024995249142,12549970998364593945820586321981302183522278231884522119890019415521056033454655979747709839252479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 699654697869548814356992110173600194638232738886895050833247483330619818914754040419895216029340769143143668214500349741495434044327915196618656430349029654181259303263149359773526528365946652320411850015179786519375327167813744474413432087430292225795781870393174675959366693265472499214309426269704041460066382649339139747976609590135929039459580273266693555309578662161327308110634593508322433614418428523453106697115606917275095323230509137067761119629743886045878701475368394713022553502218023566996052222821020255653112190066390370038961596759582731099177634522000841807311700288945160041889655972698818411807767738534292632127160536254332649022012498857829182975194494620916067412339730467645984769264083507979195140136167437791101994644310265368665514550591026810176311764889852689792894518542750017833126064643773793718272895543242265714211945142774998695867180587820557261435587594391524916208295430888715834448257838399241660570730338181309024711398968346041683410105998500904836859041509119843764807280633826375826874901218401886648406238133006276028362465082307331184917202764800275833766290963049428102656843904725273233048074686633575008180015443260525681040129184385607777565597351086545024914979302662914751455330992021786153300605191548932526996727643421872782711152964067630769658283922125384999283176563607109003781370457578133889791265246251423677931084189599280222962957948008984568034186425112717028464720615598090938500329381515836715868834022461528847677066216460089342013358365294760267153184275121490227646102725511994846282026807846117928305086922501899156738893527415949770353155868256622140925398037788136068874664385468550703882696222685922279606984727064531431588007612991620683527646186855170213172319612888976891908478875170800124119974137479350873613411560608379692711691948132114053128424163766135366956201667878325481156428912880562220129389383319799706261742845347280462762456410235339841253396056580589195691177115200060463841280555675815354273082292055734485873960926487427021016973971126569654744908599042663950952903864943997731477215620934992166418402075771555010149280804674753293367161588729162298563480452064705709460116288287887439448662775472159453952295342794927619935707680477564751906474734326636888069527039649740975188128734651483160155199770344869787439569790017375960661827369703631578904017631400163669670685661652679748789437801752067364450423628200865843101485233335739035882955193299584637354971806901835741446199541802755945360741009477196253616072024856548312177602569358019144850757926818040130310783232101681366616858115786319572189781313809562704150773811602608693154243807520325845920745201979960324086377689699882687272461342118374888666350253810350043259371458774526577724979509451917784855878050136534622437263782985369632258382551559733925860173022535710215563388963167707908416358851639052693658421559038623135402489999871338078218533628154908227763034450430965)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [206045106723640617574069505171582655527,3464652664718662606484252014861496443765302888438173745261208603401261,1109328481019049873395005070382,85080409565427757056632295203404028975,3783299521305104727055732284465,117291216078102665422525656852680589960493959257138,78429725772089539681106878219762539572,3464652664718662606490098066083097825774595930601836190269321066454069,3464652664718662606490097709238502889275412881763407479942437304146998,9637101268396849053753654743552525476125169318994714434615,9539021553781432166818720533814905688373570015174963895352,9833260697627682827623523163027765051628367926634215513145,10004900198204662379759661356690824917453904318397536312379,9710661054358411718954858727477965554199106406938284694588,9931340412243099714558460699387610076640204840532723407933,9539021553781432166818723860437130925633807625253721250878,9637101268396849053753658070174750713385406929073471790143,10029420126858516601493391582503004627131566534273716591680,9735180983012265940688588953290145263876768622814464973889,15603408449795164928201843077929109051515779488795381226010044448714212854539489582146,28382434629375284072423763174200571353074473661996384289993317869827595331,35450833889781054274871405708042580631728240856615827011176523373446634564,4327494371311163851913013392116819652504424122706485901090464655940677,377257298153073543187424794318262253062401140514830963946793478208492247653446,3464652664718662606498503038733024542551368519329040625167994913496135,81960142423692594214991158463543486390075753259898863627836488,3464652664718662606491559746126392975393776317552044462089989607529546,45169180348115424109666290039999557191059162680006116207487482498136611916,3464652664718662606497041403100655682586079650507391823256913723989069,422931233486164868955597131675925204785473406058659965564845431886,28382434629375284072444718184676621837786368930088039439280543238604397649,15603408449795164928233109673190731371459087818709571997455373287918090001127147969618,422931233486164868956756950117938409476341402641581362898898558035,3464652664718662606491560281409618601772384517062310297564425859832916,1185383429487110805536481946601925529695585681376844885,45169827386835435725021362048004850096501639116066921360175876073605766230,28382434629375284072444720378847012703269850539706174318895104231425121367,19064736052524339345556750728970550900455629144242017276760160053274810284079401016408,28382434629375284072444719646178259170018596298813911998031778915736034393,232508904483842327121442587501916918467820323051560729769906047286550286507099,28382434629375284072441721376104607052957043999350781469447983018342030429,56377825827973983312990,3464738233366246603890889916017647402814722941783039098635768765619295,25151386313074542980998493984037984,3464652664718662606490098066083093172989684296476116052495287120501858,28382434629375284072423765366809910057984206120091957681470630431866100835,3109849250008075445639590812772,28558900489821458171881489800272998,85080896392745624008163101531878464618,28382434629375284072423759155561793988450766625754169238795666011636046955,25962752079892577376419072032873580,25962752096824622490822376517246062,85080896283817785163665322033730821231,2179001770811053883106263669872,769333376291756500077218963706521015094655421181631601,4040782583748739252703300099189,213351479115639299944514897552012352635,79750602612836482586120920705352959136989127870268863252995197,28382434629375284072256126742718898751791680719069754878064685242254498947,1715108210177338258720696478599544577170569,25962682755250377395123677681917066,1682441102953482770619957652218176937106578,3070215825937757376390993779860,26861594019615182003350,29856974723800339790458168908749975,274490611761449387114373338842778410139,26861305789239030291612,26861197702846362590366,34236126532745915048282872962641435930168630956322783101002476014155275427,75109576449606548619117637523169549543,302264663042668083249224936,232508904483842327121467143354281018283145791965175824326842525328143122898169,112906711155224912099422375519158583611733046336764,422931233486164868957336823919666718983532013053627076906154401040,10142324021732450346710682190519575,51628966332569740390740601897983717797852094929716283029363993,28558900509164714169729298610035995,3464652664718662606483520371980345973673242193335619389522396791840029,1047127015593754551026696935964808367849270505437519487175358295248808291530591168662373342499,51629064412281432358327078030939478206565656032159873210031427,28382434629375284072378859267813491170357364415473248971033373430195035474,232515309331421971874610880803807249042844335870833078515896740017125148335479,84764543947295028326454259564591703933024114958143433091636545485582674801654034198819103022750408058,232508904483842327121467143348434431881777917348606183701144640514746535910793,46051916278451360252371190712678426905560817703634998104960490320735444375,12683686115908853016315918908834635126297007464774557250208158449695160900266859637891275964947870,28383418766171363138271748070065840896160880396246422315919260693805538803,62685482887523626125744179061705108415706014032285515010865556056681045391094308202455754469342104656036301118975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 234988747467321318465445610171681028329396817035368538921249480332594177478955436935788979230387402205711730867276258346782016532818652283508867250282896133562393807248166420499936290240678869845958220086454234739097764422848982483753469222966532730545325635786848609238735773077268522771755151134564977138546833154520096340404312529873369419155963195117476533774099855795074539575818533449044236155168329396613600080997773851286307316764162704618374404205483940266078200865445977425654061072220944007454001769118429899347679237125305324083941953756623256757225254602041375069987692907879970104183285341184327870198650930377461348983730433120597604377685579882103015543598132520064718527427234259427940958899025738498869522309232695159922886605006677217724959428657897418491771716126444386018051419972574465785497975382220125213685611768037712856846895890389613811441246349342144627395860364217995903134425364738066788276497290586583102007725947230185875469246157439904668245291678859051619303813517667929910411735908315328055445778369338002755417941267424500508172810362158754610187093584432352165920971480997345663676683228809303935921162186194796459930658946104318248287991844648018450155472728130536617597584085713492059509684830995761040728040789316974622234197029440257230009590183973914177528494692663359994987927845336434873004896533092524483252303100338303529165017758652776679621818338435082895530855109881926443958193582120348205612664694908052899377393740390730876128219560663177441121736160031193749744960543997396368133381562339564962769120734575027939841720551608228293917611216796429059811028267373706706757411345944725834588856520861531193249068854805234992751510701501028982270397005655188046010280647768960723806418517688667726875000326055374396669230114313017405415901731295509570063159878836610528697901387202533133246707296784043301893686338846563707599047862405444759257556742242384068934281467933973261531857426388372084205724121520566486730667431601101640072863227641354751005168991114142977342500739521620723882548896238928503146803592719299459484024111678594954419855628710900612929937200545166239471185610363040849596462335586280240356065690787756243782621188548808367218128088706984538389180615545833768863682714013934951246809616310087389058971003834755759366065346358310671149089605002961591715105625614154711052081993050268302509782264141310596781102424230841822601509781977831127150836110342541619235960367006659363639778697651759588689344817718089340813933265289172688124984914644730675903559022934991905683148473854638966884505977084669629912881047480917876397044785015583336119657171500810674521296981735652282111913014674118189537449327784511779721574205345978474551077855941930586657636303086785482912936804938335370100778600938732056496065199619401559852666514710081045823166557644576705253340927157409622324143471123231586754381865858357213822721363354063327926618101290691112966413813631939505049925193186325815231391534350927186572859640859498393697475330980071559457371081497665995944560402136627901161929750826812656173056220968040045616232454808843916472988484031298833615975874687012026408408871224528)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [374784271350003903954624012,81960142423692594214991158464354822411272667781703504770670273,85080733578840224238141605506566135492,51629137972070317370292738032850758632480660228497967592808235,2337507670653596706383847399212,20852842774920114567121219762560814,270820635972375050818723631,3763492480381246578311063052082,304685907621590061551492924,304675872592813963555413822,20284826328604358388657923291750207,4040771704006748634177770757952,3464741532411204006026189741857564217913309660570312320600744488378181,2282726171950460686516552429215857787431886971472412083035737828648025692704022414,10385851600766894692003453246676880,232508904483842327121467149344977790825463471316069771623261124870697590759343,422942885160155637185868090551666908275627422553485690585480470498,232508904483842327121467149340591724790526139094020747874189038965990967418865,696981372966463282975253967034955984936946,11330150700331334454494098337240123338644561908,11329769582750667774235263682735889209768419324,991021897111218336325955054618727805132798,422945695977621022322453911672929096487761280071816227820007464959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 40488350883327219342958055402772226843368862183248163656148050302473668610441264589548470166791218808273868525382950111791336844368184388294624963804348549208091978722575659349357877315825643792190592421402563887136601961850948999596039866158367121063780746726891991216319690239103781839820121612418790974101667818251516681128997890016764568939432158355864264733444164265992537338677285473884786464466313076227834269904217198811233291900895548459664296481041983371067182623943583177727862544125668872123220750504198768029013662465669834438654154938605390317341781284235852965801860780482791740112084846507252558517774018951763639955822678332343443504896699117452611044994095202494876720482314653148585631533122646956368017843421115433251389875642870357320443033994186292869144847636646297373751919658049272888239368013480883268815733691087277198990540052128921159529681244716939062933048778589366783214723731986060129147070451003671115811118554373262754280892138651752983555385581163520422601219155348873910874110217366656701466986880549366812421020115453487171592417046368754329306044489879851395442873760685683377987837011587870983830812464477504788079496642849565938206431121743372675047653880710184957097447132794883031510363284375101887797019626871277847617104293380831029208387559180621613282790676578471960912409138882881672972461865858947871577823721592793268500087041743090897819385408665337203477509449090649471470922000260550447286075459325677591262819410371180165122019115410719750358876433509604828372077692431346528200814830253370598835330192402742178719770675700021611256495407231828675855367517272900297016990431499316233931961554029123489053782365096315235705299633097640466055991258862285221148786237070476317973103413820476439569422151036617377404692276488061216529159325048879452667194836084234216757421792545047040782804509686847140321828461615441766543706660905987376770889241103920535090875467223075372676218232290637332477441746011377063928276867204444270687753568589384048430263478194642286864440181060128228787906789002075546743918524107019518081356454886149734447413619852577454642454717628261150754187002410836922301185915499911031931910210505096843079568195592789502062130713464368772371504451179942396233553025608296489299660795124571007432402143524401282405134160536899430750500019784489607243561670739327783429563615379288233687923195341966534102318904062621697621151805745584268843654473651024726088660306006893254011973352521359370907369320376614371679470718965220737608480404180094924955698017479189236953128807344444913452166159557459398147353999688999693021268028029682923096824967714618209658250386390062121274794817431430747729173075324351451411058648451436821604089085720494225988796740088473492505440452478707058657669488523413857355354816205887493724995680926946427124731521470233018513642061905532848943819263441306583902729105532346731545932779397938109958784310289560270847483709429)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [232508904483842327121467149340591724790526139094020747874189147058982315302919,6302340107562476950673283495778836348764852877657634021431,33059159596418252709948,1257898209219372878658545164349,2337507670653596726175056699456,3464652664718662606497041046332297289449610289985463556422871145390160,3464771155511046681233817954781685501000838823242283982231301854109784,374793864665728548914569307,16530282385046878003294,206044457409234731477950880714941276255,37635303532075701674090,5621571811334394562057030116293761924839036769176596572147878419701918,769333374909110297768320328931306482190457007810846879,769333376514763952062525195121878197821139036241436832,769333375979546067297790239725020959277578360097906849,769333376247155009680157717423449578549358698169671842,6302379012005311880643514618767238421713907474316259532963,6302328118864099899479651351763647160931553384033621942436,372358007833314454061359269,305890112173789270858408102,301054999191141112865398951,461828407164722774384025768,374784861591768865961189545,305890554174958949322236074,459410260233429169751367851,3070237587045214272090736468140,3169263123504034425896656478381,10304672454427731124352693495111855,8438482729259723576646547417538736,9817855003816565987181850761928881,10304702149267915897954249730957490,10304662541236600580201619781918901,9573941134288273868821874663760055,26043881727983312981501561618964664,8276074915343749669611879468179641,51627347837666609980143655263631191282169287487148160394141882,10385831735697826784416854743261371,85080895838114635157125884663571357884,991017905614108252229596493698750240268477,206705258046713362281417404018794930366,71786750255154611560057517348058439871,3464652664718662606499599566183869527590150773860023063122593443946688,2786699488503938848143334223376461156320238310170280262038166002021206789978267841,153551436710386915750322404,1257893372925798622978890539240,4090226434055945436083524837610,10385831803403871311273408169550060,25557103904743619926763001089073390,691536855745240747478556471756207105450224,28382434629375284072441726490825005478847948600427768041846239788259287282,26861702297321798934873,6302328118864099899479651351763647162702440815109738897754,212686865177167964631703080961106026845,1306805263329078408968044142301024590537060,3464738238991412548071201027628344302246717871133671101970736806666597,84414172420100960024646239719670456680,29856974740725743986920746115441004,204721720537254611423800292325132116334,20852704107498286742609279648047472,6302381995660458465884828012401320415759677411407003165131,6302343084640866167925533757496334177440562091858978972132,51628230591018937000546096669703978267813512960538181188755956,29856974723800044444341829394276853,3370358679399947391535400644739847532987008022076401220688664792965631]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 259129192438099526505264753800768942792811649881350255916463690265867800939870810386228667634744282430254014475683977067517443689819489246803674860097129521500707695388653890745934139869021968833125083732398392348319201732546250700803439012742762082621924423570430677963543795286756577096388188136305529609925060484039259554990239789783578191718154033475754453086991353382191679389588081683489042134033634282756439914976083860699083799922736911342297337916534555084626043348436008816394181334442809216932126504761257038959690685044122144410911684151629473372930418318507893469878953792372389017753047587551883867214913511436448196231387027853413726467055055565457401419943090809542525071836474053641925325668685792868264879440756821344539347352663908249506204865078681447397642672507674062929047839719321747956568445026618499532143127155367209122468575237422987165655374918019988683527970203159570710347524254764903329236413551354328821750335731592096467331235304138370347278007892903428669715514060704594724982536416355488311595013057688585089368617786738278985383168461578719979729119450802744681429923716475594896223091819533941545894732475317112420585275310640329815599755192700445713812045253459422723371738957511404073717009538381732825749827141526427448157300272504470984869293554210681333822579409743896437672487948459845444383052965491323154441082961033877618573157332772470855572216699809994645919304412801459420132682807254013763648533753437424049926986394619654320849176753149076955330802534673330106776876904973483069604063210906276633128495970467438164261308452197870326558944156961952437423633955335273205100323895714661868307570232735886616057857549526683850328120931693842822899723170718976971754792602279937447858498310509707370485287133915778103037202885046868278765707280129500691154809170243470527704236533886228924625343184749261661993048132121671117124025491331406730045733675279086089594942903130990405164077904227200114425209698129394964281228349787717857169490443480351523275383094917611535855142346900691268506159997760861983332487235537043645003262706351639654834167494051080615989032925951412969741101947891769969787729738867289996205690627185673890799120351750464471910541380200660194885654484262917151051637674883293336814636620369195597916553686090169698980970942651142750636188525584395995997864145052693567585844815874669323032668855476070885973542349326707901090035229537592637588509276021111194553834873648580374573675801807633111465045198177311952209477695328665278311344662365481632306302919972146237902729060561372113282574850950876096869864403381828696230129719347591038756574446172011878530261397653626252591680120243186992866902666868083425205562683299504928382693017234979349663483670065357979713716231032953347077985246498390112130339990146593477051334052956629303189779167995787424839034636820384570999803461505977445216655192144046356194355191364530103448831256118051417710630621996129388139890011676485066392407868257508749131726384516788047758456182767762241378755696464706158725783130703788973282144444121571246920424488633692153090226410477319088418853792230031269140099049041157152164624285617980508866448)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [769311085983241382834480198861261562294907037575062031,307094018911444295491428880,422944692573199430004522183967813719248504945810395143274115670545,290169057184637907912794642,3733781917667456045622030246420,3109852884902137712962876285655,422945295591852714227256009151755848964784374500270479396090192631,2248670961509864946656350574660313175958344,10304583298561663710102259663938379,769311085983241382834480198861265546791626958838211490,696978714510857997583872163037142301582270,4505175245701800272132481388374246791570006996,3464771155510850521804587121007815632581363583666780819656857418507226,6302385010741324906107098757855624231988314135174504031206,51629064436213521669620613317823198677280301062773384349524976,1047163324561573350081786503515123398081398148792127620365730620320852928566877072603552719871]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2077566671559244330523445670237958628898632378608863669202927582554186272158496834711791569564835782014780937390119286153654075790295173674526868323532979401844530365550984397118190298629549436383573466112526731297324883940645256624679777760037360724345682270934553539261235177301149614593112867923019755271095834216617129459957141559548288030044531726046953343894073636683732151311632891839862521118211549261663435836833374704389977310248988931502221774554087262338493544764281944759662672512085811986070226673717779040876343149320227008708577044702962728835149995974857602999855846396637764138227615861315166491377395538148392555865497523513277225024014569632963721301972409223956787705337992560873287562688031906666719179258411062522415470719259819081409823635989584364433693215901165955509687879668677206190174295047104580081592312053176758595209004318937396233443740952007389851135322220018060648313366560120048909525012271970363904947574847088033516856180540323838788871285017880823047991007534459779941750467933842162260479969821287381108356567442854505204742446369040338148116055788275437244794236163343654827660556557666121212127518697149353611688795609701828378923067912520110070150087225464880661849383686855320900440133999585781036094992204046602702275950299408251504947574138858735797826123931465958550675401216275401316059197825590079066168788911768624086425564527018340458558400989144293990369631023322559143880921168117012299224122198908767496250203573936088042054366891142398283638487941073179162618795122594106774980698909688127549542111119211954463618983675031516142725645573774624595905210097233703922799866704954433884477294429998392097416070742629174458160521863557748960169091461535850597919023555230205600933702013152177883149912939558375053868089524117596561370682450898314519909193320641689214687041380702654528449076315153425768715326069488728596386751542046977767768071564988168362432522004951088466485076970669811770337637990296232401065585361584763247921120045631668910113337216135553369415219106124229159682959702844241485385577137724851402406944001785377119967921368826799105969740430955604058650918434352744387808461799071537929242645141947005008480979908492121917440733163466482499969097252921201034988784286290873780117325533454508854325487711039292521127617425352231386424798569331421605848088703387702631355913364861667009175278386033914498397600994270286113707993951855493828360062947301495770982835068582710274219806920301116275289436501678013892155942869107543636162077486590017745211934494757303992130026455866688291857223159164918723492502855781099691570678085831034867201118425989812890609495038068881232628952748451020709142462994677953921568654956194172656146045122125207345628330183567754840267448900742252182074297373246294895957409670110467130160570321113938845806287807077242490165882300217709789)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302166484090162351093083371753655194866371250263044695211,93910044675688645365537133650055262176468784161964,85080409486188720408187519901994624174,85080895838114635157125884663303546032,3723878398533872721526152504498,220049883060769195809973428,37488107697127641097398,270826244305052601908143287,3783299521305122776650426033338,51627593042941652239751175149375038323315230949818475114669243,85080895838114635157125891260641125564,769331547006164015474036639403364282206986651391272128,4129919095638926508367939773633,37192959791947214529738,3723878398533872699523302991053,769311085983241382833344364072886256133699977046435050,25475944480814817207829395441788205,379619974628471217819821358,5709671415984737790900041144030294450558182718,383169562539985425053913739992918777233044778777978187,3464652664718662606499599566183869527346732144427154418364253707904333,631607277945756658586032111525663819474301,46408252830416905764208795625849718115499338048911,1904712945531636343779058887434060985445471417497770821363856557851562583833912736,2786699488503938848143334223376461155740293702457069524302509506051703576555890094,93911516579318256808798163801464126171583868085702,25962752096817538851017276697519559,17039457217298220089941770164178667458045912520,82964478701354463137204886766234085840666025920931519379318217,46773717442720456406283881599269435939670615860699,12750606821803393553222009886590263306443445135999243224358947728421098244675786089713572880983524,45059722964646792512099941959281606077617442559611526081331588625083966950,70271504480207153414231674997197656561607399340801451156287831867744026777567495630306004616624678399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 963213050215659244351905456215610565246030665455119136667261081856872139008992805834568754334527988928624948608760493774992219860699184306980806390890374084093236644062853310739218540770602100061029905692651028684452003312816582240393281140037810779835339310860844081838362701314838806549377988575730607791061525802999615196147788255300655045177472201943244939410336487711179278491984146839360003182991973010825250245524534589743812721740416119185421466613519886743202939867430784057711943654376712403322063391899633979739323137821283984884442199825437346200129743915272257501166427144070454830417895829687033694985026726031897878256736255080158628949479036343580702254001010833165976469194481097632130243137703143245468309207928841325331920605225593222642978191833269647679214325495059365372087385293543538174127013989519352042982365187825237683086359754827880993202718602421087950844565324401866082863809091707599478262547076188461391847530173497662214243378249584637484233373264418462055655310887937109065750272156556121999290107075640105579807704717333234931456090428348884909113307765995586728847278382363586325320894604060517883243496371071854958288278176433743951135713642139547857448878031779123267302485045478721258561672928022637379902465635410902734744032227151321858877723806721977226027232146754530384948443315200945405758589307297915072992753664916860026760075631575933578887676740493863042261430429560730359369291378154073853846456013610389320812971694910184556176976692455283386386020043091711667251476537581228834531202600592378597045842612138821637214447474240747685400968040643968791368792160616611112414692370387842508606726067953199502001047908958055848207594615988115712790437295447015166333167487460149185715181513702810302665921883186489248120542372089698387844668348164743596879447554452121507830221948483189778144167988773945693540610510322383661728321034812431117177648959110150727812296948340299653679736082581362773153017100235170488457358967501108275535066150994239605511202821707470832219760785470401272904632466999490439662414067922948756716515005900795412617147277143057012872308548190822954639785830671935202741685463434878185332701766220803812249156485107865168555261465119937094402885960561508904861408378325192502295314202665130721650714842809969916652379805820772914133497125064061323618706196401573256147822898517643008038071314065614287721817158091779987586167982299929414427302015885006900438127349892150177345652644155868588861338719231543137527406570673340200390743398792189923860503764870579344212943609010040456227609823411976770400081260324384464336629107596886534501393175232414808376067426936406257292172411406540811010884541231526273271971677712838075058890283505723374515127007313566021156313953285735747104851279647527073881779159680608919203282708278759532671555670641169548330625639136179294073036976250658564454710023353112315469561249336412646764114597659918554759600)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [127823122020721991092126108919178370089214692562851256950342105398651760942774606576690690,3070159005391055660314035693059,33832327020622881016240913838122500,99037871478161928810325375724958590514,422931233486164868957336693251237821343162042822557853734016329268,11463628500450274092471585412391653826584946388,3464767850439556772453457955955098502403570133978664701637997206054614,379621450331966111025309402,34156647478486546852604745595627227,93912765622503182043187285120320381988767903557361,11463628500450274092455869376736663647313766188,11463628500450274092453437948185676761522218833,93912765660614807138332393028218338021125943240608,93912765421049374523694071660716550536086114576289,47375814720003722127266,51627593060901315377777152592664060898769669369537720996898724,93912765491834753145546915150384532734968910358437,93912765421054026983998037376193258678570701858726,93912765687837396492007470105288306615667400157095,93910044675688645365378660397704075655038427768744,93912765655170289267597377612804344302217651857321,769324605319412490680592692229051769728784711351052202,3464669120166117500090927676484238723182109555945007175587516242864043,81960142453624878766048236132739305307630313982161584934660012,78143664598509776861636076163429044126640081871927451950819245,9637101272050692382740119287914741378223168614010141681582,9539021557435275495805185078177121590471569310190391142319,10029420130512359930479856126865220529229565829289143838640,9735180986666109269675053497652361165974767917829892220849,51628402314331517714530505569137242953326639613747684909033394,3464669120166117500090927854911978383234553303550836058433197476816819,3464669120166117500090927854977320573862773348497065338930691914901428,45169827386837444446634508239244696617502029400363129207625267205819148213,19064736052525443651942060330670293959019317494159914199975766431541470642085394786230,6302379010178434833979885970854172427979548512543996946359,6302343096698700701702476951706767209539086260112987563960,422933242207778015147818341647442969527114357392167635828338730937,79750602642768767137178038252768142682546074007387889241597882,51627593042941652239723931290344536013879369367186607403476923,1047131988947579934201333110087106848072314200097985196178366896539054422004448982676124968892,51628672060495340184425637389097383902882292384270200805304253,28382569432400834560744883180628166673932172576403182349002042281980897214,3464669120166117500090926873543064070856413589912626045606956315584447,28382569432400834560744889027080578430421249792734433083849529041617921984,93912542413597389217462656299106605474780762384321,159522126871225391276253376303034509274,6302384988815811719574003195136829189246295883526783870945,23253223081906601893077674984237600763482002072385852384113065633038462032532604954623]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1422753934241023728732455153115526716781556713359990337789373141979744592396258847974767780717186630073018248463716503167061210884710744342853135102270640184255202405610443418003796309473341449195228871058056808569178429908711137915670268176254833731570525724914216284307741842465548367488041414981073301082088394638926342933729536089589063270410956589680588639158085089166693559033199162390132041577588665578005960436073247634385751436635779142697484671874609894229926906281946985651297858666318749777181633571217087216408754309225496008465835796784042345805388409825174143328721137836666523306396066777721254553519490953227184756942746097013840861440707166940918796562181423191787730125361375202176536815557823465053550367197842190199381258249374780363868355885244643079510508311363731306070955695955809368130425558476220180871057625557401398824319298003250894235650068841047138679248665674091633575987839352146331765885011381599484568578295314760353671567479250548225865596286313756481262454089493442500108804334839588274747925631577584759641673664865615394206508462062583413862780772042096821718540750856224728136776155871776998046650503001693297775369431048125608921360513700273697972998705904004662820899587324889765464385148404704976965231275665148797280278330190319522310836542791673619461633117315323362826737279342530040994341520611500777654288163075179304709719839142869585545809733426921223374332345768404760333487672882148682399254707806722135655998168209405815334885866731080314040915883204050459939583720776424916104854631845085230761464302627125115189365503088580107609239557411190345240460157682490674054796209033921842141341855190889930317130154404169093049941034373343064641348351497360164076968265560546752723957454279085603622513304197741043599305266235530854806594661449907314710190148367177290294981238334047358837322449766061557083832240288933267733237917087036259865072933292964888274997788229869836216019964213487920175138988431791064242659083496714563374533300117976198761582518021700634135457056494986536210026812053946341928477377012581536148143229711314807939963386488169559517744616973562615899485702262403084806628710941479716488261165675148936647501715174888911738636659499559755244746035026526724605236492101894811965111761486454200415233962212466089005269016077928976495475350481331370057438555196658623005633047621998435972418588550918911427023243199586129757130681284309248440307047636814651987986978660562060810674925100356854461025925640725091883779890892139857804934018303043697662495505092658501919737623212452843939525552906733040070661721405909136362762155922963653172641834972674750902357642305107998334652317508575292370338652405264229383688159182974603645377322276762254240963135686263921543040090322268399138238992853072168994727199992570799795162523490017245826817054057998387430255604571624709720253452158344702477304236096226892429149054858639560785177617526258193099495024892809907160928402802709319572559906875708978574903060483894877256824085473324161167782855532)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422933242207778015147818319883329435416278722294790753397147576413,3464669120166117500090927676408006831955062385448677554125067400652894,10004900201858505708746122574797278479049771232749793093727,9539021557435275495805185078543584487229674539605978032224,9710661058012255047941319945624038033345679758962717927521,1904721992009544800023527956900189068050517110586875724647213585582902888815470693,4327494373319885465059203739928114778115277417116546387435418335619175,422933242207778015147818341664059698866463874123300026306894375021,422933242207778015147818423347112989367681477250215406312304715887,422933242207778015147818232761738339718642804724816030202746513520,3464669120166117500090928523999675865086211297377441488343774815496306,422933242207778015147818341672036202864105656325647017651400386677,1185383429933136602531899407445359002942333407431272566,422933242207778015147818461466713452507305921161734320219112122488,6302196416374713408169425206340870026960588177249792206969,422933242207778015147818423341797781156466120446801320773419149435,3464669120166117500090928122635274252188985902950878551866281685198972,422933242207778015147818461466713452477591732998542346982010103934,232510008790227636721622127918152165005635341448432238261511887415309320628352,232510008790227636721622130912038447532952218470280889105584979792528441059458,3464669120166117500090928836313538531294650766457132321288932549437571,51627593042941652239723931288397295938910725651355943776004238,3464669120166117500090927676538691213779439647546048037533993491245199,3464669120166117500090927854944655460804934908157670031576678819309712,3070233960267827496788071065855,769318393937453834343190247293191331398103995902109953,422933242207778015147818374343797023472326198023412794392065648899,6302381995660458465884826714000249713440033788704876439813,422933242207778015147818341654754210410507646123634285419847362823,1904721992009544800023528496431408729180783461599071620869339818142500126284589345,270826244899466171747707179,270826244899602522196093228,3070215825937757376390993586478,6302310167971042274831237546297130969481251547756925069615,6302310167971042274831237546297130967415216211501455288624,6302310167971042274831237546297138224511908761428737435953,6302331125539949017473505960019806195264297090367266007347,422933242207778015147818456022195581742575108658801084235943029046,1257883703437703089611286554935,3109856504005696967994166815032,10385851542738602906428448911436089,41525058277012015151513885135600447609127853427802560758604963543996213563,85080734004695224972493117330371520828,422933242207778015147818445130504548396302200997615571987701475645,85080409565416877609771543265702488382,153688483459073867590941352727773499403680365895892342920669916283338945701449374544931143,30505942512520507894598563736070472,28382569432400834560744888661883504277228294522931426300168330377933138294,25962603507745050016952017342146936,1047131988947579934201333110101921209902337831448206544708989545956406771097081450850207672791,12683470157769351194154642713491817603271575571863131123632820327267835701086617231971495331375577,3070159005391055660314035792346,28382569432400834560744889027348443300372140245804345158722480284028086761,769311085983241382833587753018363109232076166945614326,23071097817172542261968633672025712447933715676829530845161117898703348023947870480892,3783299521305122719464814520830,17485395888047403815517693126913913571232229887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 224294874693448358728738809455861462370864972954820777236697501356641806570571506402941815937880848759895349372351325781021940736437018604516278009253245059772243963864938350512018507922195844003182960685330101653920412663632618954048411451556722671865151274579749934822443041005301986785219931179642044615110618824713594813407963051726170597164863230744180910531388823934266004414279287029593949609328378057597656652789925413405833355271214747293102587170611975020739565434482789241858483214271702896062430961894420768135576771928565352182572772724811944071820209990883849487599409170896680502488671306402284321361044688829990158550374738852609660986377871077591470074982515353850022530459763172002899566343325614931807754588596731610629365979253182722849082137671461768497864241350254179649443330451304248707424414369032542949833564741603590010754241600708291201668973225017843090196919086258084210883322648562943841981837595372949767073733678970509923368872394904692487723641743613643106981974966883407057677006737103220775405230314118566107026384546614729055810451367928890752685620902441089155054293740193501959616536221327596344872634465779430777381866402704174517502771781740544595988113155152104982067931918087317429395119103221631910006619815509379020443986903885779048812759280331833988558652538789974096083404531458217803850139565241929886139486691788060801100017001814659542265189129628814209061241105255978687235507609881596499275135900213564374913847711549582159441189584219697318252312810642961460534672262761745325080884133360207987658414033917725615860728385776847406215200844699297537431941797020975784972166836684300695374273884856760508349280443986594765963986335494210960849407985205133899345418206137192817815641213657879085504709065289965371157524254893442872102946137694168973397165396671903104423883962745911673486451417866650010727415804724249563626186796562190816867614286590434225386544538443130669491611819924713911174782440267944936530721220945591331319653937685410252057320057865041304045502840565074456840731687586935573616950055965330552290093178410889686980343406682583640162302585475225130699859266632084743522771389669162197955677231246672127220466784736023987310276362408498505390753314112636651013239894031767383589592570745422826222831891099999152658182779322605456362688390590614596394021664954945099716133126977362939835414680526346711396379719214596364966765743985185442427623651824771398350531456180733987827061991363983133419659544939407160345844806446638569997011891283384020776652310025087243197654814277751662699674692600453589618605092467335559526563586993440946682526998647471662995534106384709769082539144781049668834776486037536885790903834595987971651718504922304971556096217642355019610147169039923418348388746065929103101573881048618342775859173128371649756810064712779308602779769861290768599844056030476325269624357252309130297423630689419134606576684176037470370310763310187783438407832019827869545023428409387087086458064566771744146618532264511604103481855475620847460147120829487090481158633372965369878972470591325141607821100464120358781756711297960645634280038876921)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [147223281459855388268994938193888112905917807472330988167466552254284327405210969493875201,304682366927719370751420937,769333376202711416947650084211164537222205019352508940,28382569432400834560744889027080507649695088243857868113705137434906634765,422933242207778015147818592137141222525565435961580381405864274451,12550203222452213910910557794324610428710891343056764438815751145777718184057948177524906388498984,93912765562613485465102115550766451080776698341994,3109815400085126236027799710315,3050424504739119251528302045827,6302381995660458465884826714000246089171332138841851341535,6302381995660458465884826714000236415993887790732336737020,307093723763539117212543749,26861594224124881775369,84416120086082913803378940003683937036,28382569432400834560744888661036239305854563667825025773788604523851426573,769333011451510605607802075922188627824627810800282382,422933242207778015147818461466717346759660383225304835892039363344,3763492480381408793662777600786,769311085983241382833182055282082248813921498580134675,275658404511497911595379476,3070196483124643542324197960469,769334107622394540690474267209516594383322046069517078,51627593042941652239723931290344407264488506228805125486717738,377257298287876568737913094487643334027213819603207633442284710091740725291824,769311085983241382833263234439307352730442912725150528,380881433777776403074800921447955709418647916641191942670431167825149192088386,2727367795726061262252665461055524528015080777575718127665737913059537590033722179,93912765421049374523694071661159272393855143816004,769334106551958771161004356415802117296200693782457157,769331914299502774806627050888553042871671209883642694,249914985616113689284297324587409615687,37486108090093774351176,769334107800800502278719252341802340564508938117360457,51627593042941652239723922648334193698542797520968271147608932,6302367029883692197438944389704195730776408770933834427237,1904721992009544800023528471905499246678458367987381398447342230740383118694067065,28382569432400834560744888661883809204789470391654325959621177422478093180,422944692965566189183735963592535836001863480508699564082090781574,3090491787574284851100984070042774191949494974026572041534476346195274974278626184,26043683637025878683025845081222025,6302196416374713408169425206340928056285445470174460554139,6302196416374713408169425206261690222364624215547518954430,2931567749578026538715784063936,26043881732821378235887833511898054,3486193909219849949115162045384,769333008953827143372372294084930556545406936122600393,769333739704645808823831385986356836079712152482786266,307094019884355957569661915,3464771154907071798632080765036361971532835539809606819496983276694526,1699015827992080973576570390304088124868590164545189541412579109319685030604263098400593030143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 160548207126361857999451191712657915387108020717422993653713212279205264680545989231291074902626033391189173532902893829550064436552576713693531267198036170961254918242022585213456129547521186746384318788644314823407970871362116414513953365464542027820167678725330647449858350390377166861854574322996708768919382254942539544240058760954138924128281824615260618068555505722801380466745154490866193314356754142468935524698958368246109075703446028831799157234500439133819756299778926446876960426117131770352088304590797616274314500244682206988594451195575633488939922509009573694102005477601613633114639815524623740381898834827056004606918138335131881118053541021682510854502485921627886971830052426043852228948181416213795292770134323611260596063655928344409385414441159081581945152766841729950123177619722621244449114498224148886545273554937348560734631120857403914519761423096843439943564667414054954779006265000438087021846162294075708051621276648297307896972933207478500662751343789584785743098886502274397384753078996184663660593470582932010876101564586435204642656058508219345671275279622999589973682940819143633232401180868245721601728512064267902196504039051200938824637075491635698303115584344974102871307834373863966019855423070004816351860248310642003420184769216854411371307555360964055517857749598014761437352774065390841303997043460839863271799173843605654315126916638240315602100398719150418149063812369178266730163100401759259343362558114928399911230833991670717760956799407848199208144117658338660806390644110243835642194270422129492542534017263964524718327208465461920852862441760618276639800718981368457153708599090677447966766145674973293807260671158904446164335588740031570398368549312822121802795612760582178639959859649408744591066691080703902444846786456421679579110741150955045468163165981309329333117448777786717874627397013344828409641858407957405161290305114715944651870381123558217860782301536008399143443280120002373559983691758990365117158023999720929491687110267226134949964462152709033249969506730848795512330125679731523056599099220005721734823825740676825972498918014071611207808908761652329337568749436746268878949556787566555396058066695838707255921278508026163858113673275009659747225418643561075147471888618809981965511725759036172000880840559129181372033360768199249210951883372814426511807273987122690828115774570277623490759639211876684059040885852158675165337562175730690613555792902912739612774433320323664160251667435544907713309118636891727101262996109871155574113713432244496630259968364909776065108374091040599395516859280837267217853889607884781415752692279165047418841767088748484474471419234387684856524523250464496209924726744901997921856772015824864699687958134825675104664936099443185546509542356560744420834776012090954953059211911517622316646091693125080665904436267914264413057772471112440100723469825875045075126650132323841595818732594574777485547544725380542040579114591819604109824051023553532243853079543818558811906833356935556290979173592343797174353912461225757149073461948271923825787909419756592824)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912810022539771584940354734661853026833625558174,3723878399419406489255348448416,769311085983241382833181193597233252066686984612949166,769311085983241382833181748201624997166596862208421106,769311085983241382833181193597233252066686984613014998,769311085983241382833181787815706254298765658980396532,51627593042941652239723930625649745202697511857033055936228855,3464772795389947731528778308936911660115527198008349333820293179026936,3464723423825230713036510298118757723905888192974554188250949489044991]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 32417835762099088618347332326650513546261938443154213228990200655520743094416609696551145445733699803941923036381612221545126399821169816874821615968836500991606160569220838381689486364470704879820808708980185596250482970585926776832033447957065734100715448860649836407866439704189800442086169447509303862110882978154269560568483897262818512529200223719268237079590753981228114732040319695419479152540662955514192852769605846269288223270441199200217898959830881223944205056106461406924617860288276377222311523998335204923132539998684265692885924474974441420121504494563167584893398798075655115741953320620210355665490652192838435093293865381319536918279947347882754226538946133085284226401092209606366352747083745600865371101949281335562809483037710524084093338904399397395112789574979484314606569226012703669196168030430430809977951076419375726990397947905411848112278925420328976205126002683313781926216943550045573011212763014451228194486756650217369712130815867506472187086199603094450363170044820686252458238769449653443055432875824149072436210866888041535170244992103868688197266245088517917532103505526323541267301135323241303715601370682066909838093103457269519803414353498946309247455302629947140690676103637477964096763840050949878022129787709834250336241995894041352544249342120066496492705389680034637242151812790668377310863609499556728757333243925206684240551406450230310832765230237531782188952673700029328205099081610887424001637966534286729891929695370285245831591307920494899081904579286205184447097251824004686773046832167069321724277368167803444414469123366559923375853370553553247569866581609977076737153374570619396686943509313814004988756844777988135683486974223487885095511332646782261104683709910117014618188095692274571971943879783153719117213699510465737647254566262257837621947450576800586118836721938221392220872380659965935802131891092433512056061514621927245529969452789461122620967247208235111405002726943735855712373503308125600021014139454670900546077524106997148792983696466137038258201043284011751433049052632473006341267406820729180951112543154156051026221418242642270795038963230628076884562263598128707322345287180038793088733890972539935414806682240370766819268432177571582880465909369918922555823425059094961225320372947684038606272525586119253973505091957449844618455814433109336793799079594765811515420715782546095020267446460635800798997292228963175413656689098142239189583411644561145315488100670712590549000041812927349246037948730861453315539466376312044930097350455388037149981073117515322261272821513729309314836889100776371115090200067912127798185443141265317369734715375744024682317349329625879441763841830496594095004867187625342579280763874109025481687812857140875940924099212120129758157709729379689302009299765143103011516440444871042753866958330816776300161921399804621010638913353440455197063251904)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1399368713433871349176445062034384370315231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 480 s15 11776 (Replay.Compact.unpack 480 11776 6885300490682538423430675407234753381400482645560252108290456890827960657975453524279381569422593610999894433818501958972538532500081941548218707465516499291184169016154191542597414824241511473517935255528379579600145930103853177115137852851034377994543677450814996620136331215138949379008429288043876427872142354495575761139944934736238661577010898916686218550449460459633629294499347070742221586419215610482112386856693595980968107964285245724471712784409767821468701582594189246571289296176790788147474581865033396713576767717262213563429457942622290993327987113387994466775824059855293771043797891135156239428840465681862477211091552907513499896157210740829843701266265541370721553613399423202820641212427698205962165810881497123687053238559477142628063303912333892206278866645744504565692009008739169727619150113950104681263416875695554408486098750966212593975011547385049593361529593043537076154690254284678720676703365007282298544712098235985804434584774659109904343958518261866121780118816092796839753529418068097455782473482578145580219320122487606343000477131901178438572314998429888952008500906417304897858396589108050326836306571619680357948878880829834289357128253885955012529615819034692963619877515998402617130218430508007869656799725697921762502650058761343875707582037469119390688047938277457634595603882315312248350723322638186420386620010042366912779673958312987290780019694570065120441868276723606073494735710987723845050523285350440382984884742857535769199090763122910608559855100075173427228637545759344099202520774816496794618453331632334161319675519653719398490736803212408571455564849022387208264347802785420010981577712680351709734933134393894816515848724372416383388091516399720036780821432585769287842137777385369488718196319589296597908911937954333938719424607804413615219991767634414618259016068009841813895481988922976894184113837549159255048450319716377619915060562283947515353219384793603636689134073236907966508141714642701188298065626594604075307780631449051058880251635772030721864036820121328900703255344260462335205039880645235210217399318557819377041628544835166767878488291701994479981296991317404553022826788145201769004509891424341300810702801765311443206725163155945921861004668093608774615924154261092228257881605080733851006667524113553104074042423385961291137967723990222077050036916931936841223214221799369633484293657661487927968425712282305521783219487543062408077159348827493869225478451152632801376915418060646854990742131273855595602905400462857918840742300244717774816475342556731778628262335729133279701143169304124683752061959988861055534590980670409924213544721063070913000003519955286794212012)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426758175892339648847325203572305868643616544847919316992 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12255
  rw [show get s16 12255 = 231584178474632390853426758175892339648847325203572305868643616544847919316992 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426758175892339648847325203572305868643616544847919316992 : Nat).testBit i → i=41 ∨ i=44 ∨ i=59 ∨ i=65 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426758175892339648847325203572305868643616544847919316992 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426758175892339648847325203572305868643616544847919316992 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426758175892339648847325203572305868643616544847919316992 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=59 ∨ i.val=65 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
