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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92919001391241)) (.fork (leaf 7379454313395251101828) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (.fork (leaf 1171471) (leaf 81605370723245044522893318)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 18143082815497)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44532435656717) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 88520417992841))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367)))))) (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 18143888187405) (leaf 51129505521677))) (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 103914654638221) (leaf 121508719763613)))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 52229017165847) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282391)) (.fork (leaf 122608365609119) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53330676293663)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863938201))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 91820295217283)))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 125905424130211) (leaf 6641602578041397330052)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540137507)))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 57727649128487)) (.fork (leaf 57727649128485) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 101716705222821))) (.fork (.fork (leaf 101716168319113) (leaf 8560118009301034123400)) (.fork (leaf 1400875) (.fork (leaf 90068884532267569981440010) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 59927477723179))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 62125695688745))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320616) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 31339638464533) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 66524279136281)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 136901614182553)) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))) (.fork (.fork (leaf 9150449853405433594008) (leaf 105016045559963)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021021) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 140200551866527) (leaf 9371810785588751548590))))) (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 5839118407)))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 40136939708425)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))))) (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 51133264076869) (leaf 51133264076821)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 119311307530389)) (.fork (leaf 121510330785989) (.fork (leaf 134704738771093) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843141784) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800609)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 141302345490649))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))) (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 130307900137643) (.fork (leaf 138004750229707) (leaf 131407411765419)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 140203773485287) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363537) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768189)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770506747171700928)))))) (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178765))) (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3326221) (leaf 3211535)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3178773))) (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3326231)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (leaf 3244315))) (.fork (.fork (leaf 3359007) (leaf 3522847)) (.fork (leaf 3309863) (.fork (leaf 3408169) (leaf 3424553))))) (.fork (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3309867))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3457327)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3473719) (leaf 3522871)) (.fork (leaf 3211583) (leaf 3244351))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))) (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3424585) (leaf 3457353))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3293515) (leaf 3342667)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211601) (leaf 3391829)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3178845) (leaf 3195229)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))) (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (.fork (leaf 10201686040) (leaf 10604339230)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12483387450) (.fork (leaf 1695755) (leaf 1695883))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 139647641436176) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))) (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 11677589550)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 16107044943) (leaf 16107823216))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 30] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [38, 44] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 2 (by decide)),(m.bitC 35 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,151735020720142,46182978195471,151736094461968,81369497767953,151742536912914,327691245096979,362875617185812,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,464033908625441,464034445496354,464035519238179,85771840229412,94567933251621,94568470122534,367281180872743,376077273894952,21208797225,23356280874,19596021803,23356477484,27651706925,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,178140481753147,230917039886396,160547220000829,230919187501118,230921334984767,459649822396480,477242008440897,442056560644163,477244156055620,477242006474822,512426378563655,24430153800,28725121097,24430219338,398961164933269543421546572,55572861005,58794086478,63089053775,55033827408,63089119313,63089512530,63086891091,34536232497912903700565,204530908565590,239715280654423,178141553659992,204529834561625,239718501879898,204529832726619,459650896138332,486040249208925,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,208931102888053,195736424386678,208930563919991,490440443531384,477245765030009,208932176760954,204533591281787,208931637792892,244119770468477,230925091967102,244119231500415,525628574109824,543222907768961,244120844341378,239722258862211,244120305373316,521231599505541,552019000922246,525629646016647,552017925083272,31947657353,33021399178,31410196619,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26577834132,26576785557,22281818262,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,274910391472295,266113224183976,266113223659689,266113222611114,274909317206187,274909316681900,274909315633325,257312835670190,257312834621615,257308539654320,556419732115633,547622564827314,547622564303027,556418657849524,556418657325237,538822176313526,279308438048951,266113761120440,266113760596153,266113759547578,279307900653755,279307900129468,279307899080893,261711418069182,261707123101887,560817778692288,547623101763777,547623101239490,560817241297091,560817240772804,279309511921861,274910928015558,274910927491271,279308974526664,279308974002377,560818852565194,556420268658891,556420268134604,556420267086029,560818314645711,560818313597136,552017925607633,552013630640338,30507002302834934255472677865918677,25962752060549764190518612958613719,2317670402008590994683928187098,3723878398533908715133967536348,33945864616760112255199,35421892403824187412706,26861702229152078008548,374793864665728548109258984,295012731564574974149791978,196734912055399041382967610202922291436,2476109802223759500190707257581,25962752079892577304352679485509871,27451673835331179581682,3367337155829698736959615799539,33588581533914097254983533853282551,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,120960507810074,116561923903771,116561923379484,120959970414877,120959969890590,411265404080415,411265403556128,391704363136410020340699425,391706724319651455163306274,391706724463775439332184355,31289353326164871090468,33650536567599693697317,394124871286943072905269542,33945864629959086248231,472847183614248,481643276636457,468448598135082,472846644646187,481642737668396,226526510551341,508035851194670,516831944216879,503637265715504,516832481087793,516831405248818,2525699939344351588937154597172,25962752079892577304348280902127926,25962752079897299832976133247766840,101210296634,696978714916347683765328088780951430402367,2079965361398734984301899256129,111947714882,86177911108,3060342529211794655077980967237,110876397894,696975387951878086046353748768247048573256,139587144321126226558567657786004550357399794487626,20203726429766389912307142815322448,295012141304800008190693713,114094936402,3060318349957280364976253833556,29856974723800339790458176694391125,461828554846805744978694487,473913975381508598435877208,494455678061052546466845018,2525699944067294602927847412060,2416735834053376898483818205533,3723878398829110705291095970142,4100197654363700845708936089951,2476152119350389026202514690400,2476177510334592010144664064353,113021456738,116243075428,301056917940763964056211814,3793203039553154290014651683176,696978715322273208257674721511243397075306,291385511383846930658562412,36750364204313750999406,228513546299462681098326384,461828554846805749273661810,295010370147117758516138356,278084965896596592349352310,30586784912573650032239340662952311,2228553225847193157073919119737,3268312835528038054057002471803,3060342529211794655077981491580,102823137662,116242747777,30830500685095895032031022117589379,102286266756,113023684997,110874038662,101210362247,308311653576219430940381577,30550979072081988686220,102284431757,3773395991840173693419877044622,696981374102783336584288512231770890441103,30551231273664879989138,113021522323,110337495444,478750269027835068952154517,484784271504135513069195673,3723878398533872666537954611610,3819501137640591772,3070237586602510439716137669021,101211738527,696981373615926277934134157719443315626401,3080149578105511013968670101923,3783299521305122794240196153764,2466236504464184582819367489963,470287788290532664729211309,105505984942,8600633083084023788327799076557232,36750364151517326021041,470277161668759962972721586,67797605706495997883648211980384342454,3070244840157428127491185906103,24015571433298488652639064568369592,302266581756288517379789241,105505788346,3723877189608053071708579172796,461828407236833154376339903,3763492480381354750471275680194,10304702164991478401066422056653251,111948763588,301056475002715806500065734,10304702166201142054406405964435914,111950074315,3793203041324257920268678074829,102284038606,3783299521305122734857978089935,3525801946881099906468214346194,82956292563,3525797111177821447951515521492,83493556693,9817300338970708342938067867996632,114095002073,102820712923,24015492156778941603716304036172252,102820975070,295012731672674566863458783,3723878399419406515654096589280,3179178735880328632802003259875,696981371668389068341547059902331902628326,32616672055589132177897,299841497570000761255694827,281711300074929634634568175,2466266734841771506305476989425,297430878405763610013012466,3050428136091370625695795515891,302259054439693164347757045,114094805494,696981374102783336584288512231770889916920,37192671561568915329530,3763492480381408740881655828987,302266581756288516842918396,37192960000856571286015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40392871908674161540923729449886366291469854688304641429606733498129123251444161967561232239017764543097351692307711432111126950102858542959551184271916324266614342710569012554724880652415424807924001714943791772832731509962396470514287249473757678985307517880267924914094622331487353590042204979023511826001952666455630038508393847804475864645308285228710298722990045486064955669243365238439774330667926976255465323749043442071595604986786250983869630792276844616940798423720631718805800480786561021278675178227323536918711473810088152061171893630953640553226497113871048286658565879035404981072802821423171015026836190831137981402906369126503093261745276373328437427167893463705590611627034711009440731220874027965004263663016687958659753704993228999087050289391803435335044154115598075364884169386418041894415599382466313556671437374578470376213156815551095036418696355577773759066345607839512645411317702882501280490479658729276124195734187347253403361849133646316711680297545640226409447377179097955636478577916818388139980662556300273642553357553836436046158538866852240271255947843917399762190788842379255789563382418091755105576094748261053209851594523579585229858371912289968313133199021213320776879478142151481407033979643781747887527971730326283779642581873021854018125352110440591117910004101400819647402740434342284353552919400079288090106813199516443236490481134736749741551991299658680226426040343618222385568330467143096862570373447132778471562693987283690377561610052144711367989577609326426588753758018377355727607903212023487279707770996052130193858098929535102786745480195505376656187676782080694980566832736441667509821611564469724822560110129507732317757564099331581941596255936798303837359311665647976505777245362728910150445473634896734146273015221281848801350014363751233007906958806866431380289846785963800677636747017088884741817299543084507729778903825514152035586711146101467859958351091884436650429430825099797665400304427626568122846905858327848178736024468476323452926907533422978079982344325840009077262877222088738377814274907921037272306223011345592128224334469308772517670989422652532473095998384582322317825736199358839932026732578747621671535094983786924477897762671288941028565414750100279346660976966001697490234509187682284738531722932898152385974291482034227807474207492216037900915320929648024747841263245990052066703822842999287965158792881690008882350104770030305812570838510024186122343652358510415496044932532350857260242078263096881219835829575779345871379696635757076102469111678145494205216081506488911721785323850360022005294622160974250248559948846171238757993237489333269771276245521493955338967229298162514720458024117369669185818814608399482850428747907583711246839467333969634833604001635797187406391831333519348673166198136454294543233483024089035583100956431283070002015890693484311480812207605798864936606766941858459531859973009115876174825377280584405940407226014298882786536349674456585365360091228758819211358735969215171977618404830572469680748827755696575953919295334674902338864006810437594919863049186766331429412287323770549823469671343361926958116562463977133347667514808787105793167586698920727610635476521764404460081966741947944969280715547625292988267903035765347058063949631930600354698777385458215342523306905854781743074116093402894552433792664226936650251431667382187694441866356809459327028609003874544052077997880934856897255482337393747709272722578088310075132079458433885590914919313752746283896589904390061739165595481949239188347687610225005073258455322564495311477991386465917041854591783030846325818511487253208275911018383736964896658269154055447670275516058370122146812412202879343959837480440830303163491371157367744359481524972612320444852864279882208037647085296099967428523782067763146277842068618288385612238731755728051807015146608286851663270551537550700044887628577538745099513207439788811281928269528715650933053514437890968183523940644623622591262619534956832156242140354996518854026360167602188958802113970775297123768168764046654953294416238192197031247116963277163104553773671125821280406225160815242407322133329392015185043172032745202640439310967270157460097809697820854527143655525216254617411200804459376191157000835443410626984680892832583243954658973037838147978786998964534544179397668511417840914525061122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37488324078818037895684,37193104116044647141897,3733781915305984538622387294730,555392668548685884668290331002590109766156,3525793483219698919142050632205,16815420743458435572145318164672261282710884884,2476152119350389026202514788885,25151356598886822673028004585443862,3070237586602492414317411734040,3723878398533908730519077163546,30830530399284500837764638853992987,25151356598886822673028006196384290,57159562523592106204728568221783953962,3179170265135377921183987667515,308312391481982579375968828,301053078063303184671806019,86177976926,301058836456188620449813157,84416119848346442007584596206913098410,24989077542822864908519858592584363,3773395991840173693417729036972,70456386216624323759461067773664432816,30506011840789780536712606355067569,372358007887384040822149811,43204940494870398008804077117526119093,115170382518,1399387989268140332179400172175729536307895,461828554846790351815905977,3050356800613450062417428124346,3050356800613450082208637424315,3783298311641415349487571767996,30992789678531565930457468298039998,30506011840789780536677421177148096,33832208130014993213360860153287362,479948568225676996370371268,4288379048182891887777912722117,3733781910583041524623105069766,30506011848043778176238361639555783,155536471362534848331535625870132581064,250275687080264684822008523,101210690252,24989077512599129068293976579412685,479958604479581744309408463,400169500385016218778800848,70457359891139638563532955323616924371,110873776852,696975387951878086046353748768250269405913,3060294170850303987673679401745,571733533401487125740041675792066562626425,93910713747051244295934000674698181308205105451916,1399409259674658869950084710455682775782308,37339939401337136812965,6302367047788202357346617274984161456245737801020794508241,1747827821989295870412966774312010400830428,6302343090121943371826368629877283114816161383950652314604,127827554238120172265009920110431475267158155505509487612106393885469816441082320820048895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1288207435618218698305057368558223708432887674229024658194863078131026892791071156308319884906774249193198435997881618376216157965454665279908298561547667526746502119418102471231143155957482613626197529743583991451090778359640955515429671380127302481433169556955549598360798605458898119338266967301999156430045174314140973374468479875650187586978472803212431563239997560269852517183088209488892604808727090200552717454320539797149747971408894469758386444814751139724139465213100088526966265239122983697033230546478333045817984804251131504144620891118266042855759330055830692411786437048864774761494546342299571150419032142865349447980226361920469372680381555255030522376417549864490525608289700396300054197681936408839433099301876971422730079084260142071428560423499473830724178381321570019371651767157344366753393152448271288104045885959456069685633116605962751260329807548599700443991009419489259641793704277878856260479706759297536107094877868944437591592780321059826269685525488056085941514816276247103699304266776138295857772947856759724358067441074767984760900100898634655676022795673914708834710850174186534634078895040012817441213275481711911222444969683335728992579068578270032286711326265956419788595000593566256681417079652734441865406998857833985680091367556536843895964340501282955640212937301563325639733206189310918004823104456188199937305820401221781032981979429447039069591223840705485686304259534923557643745854894018096673029889819773097992135173205844693095607928498876353830244494959216696110117818741087619309545853158190273463195783940866240735264278713381867109836785571943112355693139579190824967450591920226279484642955953437207341140343708540563245486101962150113423816052495639468137596421700350141990596944014043684401565653396194924428413415576693697293730748986030219490705096713913276364051226495435935513796530588690458360337498324750438004261451871795242300395535241617070935089895226695403815736892734777989484730200752425210251622744149850441015644856849450354015963167671885785717056489147240259069442897719316796195089307052397546003355702041378116753058703216024880363999586429325059957690555044693358437729735240539281250373491679555547135405303231960810893507089020276778906889741500474047640226063488936230370461562707826455952330909558692498647336705035064734726809008388520478025622011520226363804887330959940121776169761670762324796254550430096114333154107857042681342481341163831712920927068906916246436728427737626973327345684842496246673058038122125756054306637598515812909028994741142537386393348476167198374802038543173403524025739378951072024806021234519390446604110104996429188292721865164887374748939617069066621728213498443753133042278613268529282847028475774459097997358895283761062296924144701959451392335066689155186995645024799446134213124924962342276681060024234204838271942233298060610915238508066751137031475585253611084159434223388204162337730560919648905457210443253293054)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3733781910583005487027845075995,3050424501049680358194627777597,116242682942,3773381483992360453135567295551,30506011840789780536677421982454848,1938453072505124126963317885607733932201025,696982703574227489305465605738508566008900,30506011848043778176258149627237447,305895130246575282252059721,25151445798269497118827035401425995,114097165388,4209150892753042071183292896333,696978715322273227601225813210044405650526,3723877189608053071699988223071,3723878398533908723922275439713,3723878398533908688737902826596,25151356598886822673028008880936037,3763492480676610742045980365929,22068380834827200363113491885986922,3783299521305122776637540635759,3783299521305122741453168022640,115169989745,3773381488715303467134850045043,696981374102783336583550534367036677166196,85080409535686973115830726668577969269,25962128096456822802567500238165113,25962752060549764298616000473765060,102821303493,696982703330828645146361929322973008729289,3763492480381408725488492254411,213351479155282403686396023352931914964,25962752096817538850997489246409942,111947453655,3179160593728676871368181159129,162184964378319173067663356096038966490,113021064411,3763492480381408776077034001629,374776154674522877107836127,3070166259093691429063660082400,127895220370994013727906730510039206600894300591331,3723878398533818651929728488681,114094019821,110873253102,571742174032912832430850755511723606807796,461828554846790343225611509,3793203032468739777816115025142,696967412583903376551116235834102146798840,3723878399419406482655862363401,29856974723800044570495402229896458,372366714822651027402134795,11463710174864637415327764937517344585120257313,4080405121582948001594859328802,3733781910583041515824864040227,4209129124560900398920001328420,3793181271361012626553895589157,116241765670,5397335743342004957008384139956039195459458343,3080149569840360739476367480104,25962752021863695313052503131985193,85080896313544063617944993504364598571,305895129976429694563030317,3464757989264803248125348032678975602896023978685989202817987292468528,34831632655246777521458,3050424501049698372594478257460,111949288757,2416744296976998214634350712118,454574557099129818909021497,3624823851101936661010415195450,696981374102783355927101626065837685216572,83086648750900355681845256572353123646,374784271350003903954097472,252695751842387430690395458,301057360662648111433389382,696981372074324490308988527741520248083788,3723878399124258614864468776272,3783299521305122770042350179665,32470161148251430589779,696973397761173752458366480077895551161686,454574999821002989960435032,37192743583977506772314,3783299521304906568672933287259,26043881735241000870702729293337954,116241962339,3763492480381354750475570648420,114096772456,85080896283817780883372101615322371446,23909826915584906827128,302267467254038449236809082,4576057476125529468,295011108088938300936131965,127895220419994674564521869248765150071068923041150,33649779844097590302080,35420667275173707650434,36601258895891119216004,26861378024972473800070,23909718829193849738638,2505820363166608626787749041552,37487062721259958670738,2545476756826886822871376991636,34684040540910610683286,33059484033738884519320,32321614270791040505242,304676756469138290944415131,85080734133492973311210014730942715292,256314707179050564649096605,696970071039894946381681397786508253992350,25962752079892577412450068075025823,37191554706249824998817,102822352291,270826244341085788651361700,3763492480676610709047746139557,37486702611429177890215,470287197922664710911759785,459410703171527897864082859,2505892906980809658449489991084,295012731564574974148908462,85080896402675740690495679971961869744,680637185043761743939122031412482794526129,30506011840789780536690616122512818,33060384698677232178612,85080734133502650030519274997690799541,85080896402675740690495677771059336630,5709671416650001142840272022768066078206072247,25962752094399687247816819125556665,374785156793719442012575163,51628990822559898579648122077863060862232176595370650358814140,6302322142054135332880434634072097698406047200198454973885,6302340108660476702612971069137388501686818033671012128190,6302367049980142602905539763261741493476985925700932638143,6302310167971042274831237546297130967562790161892376876480,51628770125240159304171615673593289921131463415062700743759297,51628794672114519291834547691411346651173968136462714667308482,51628990831543750125608417559830821890749471335070354168387011,51629113404246429143503634912588822666119008549413703881364932,51628524905002994255499890943193698497169321100338302587016645,422944693063657874227376723542974884555977318329875092606110963142,51628794672109037679407321561698491318320453732229225467123145,51628990822559899516333866924571524940971043067948613814752715,3763492480381408751883483223501,85080409446555291025279223808734008782,10385831803405642649075439992346072,33945288098829181195737,34535439789602838222298,31584104809011551475163,29517817253581004346844,30108185121534821668317,340930363831955191593768414,442485446296811935570007519,360275538129070279925765600,442483380261475680100226529,336094069753274360757032418,336094070185619924984600035,336094070185633119124133348,324003335781555780356019685,355439244482743809409619430,423138205676134613663028711,422944693235285401817567851589678097529120175804984439733509985769,308308554216915279507527146,308303831273901288814712299,253902021312832249476519404,282918750245189330402219501,406213243949297436000261614,454574999821002981101966831,374785746963422407639733744,1257898213499540007081870235121,1257898213499503969488221246962,3723878398533908715125376587251,3763492480381408787059264886260,3723878398533872686328894494197,35049271596843900279592537636476406,67796956609947007405797159546214553079,252583825181264243213455123227094586872,493256788495342665231177209,493257378863210619048629754,4209121874843481996410426234364,113023030781,4169507793586349827613654259199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 341200848107905928608330444175377231540583212725579459869923802187320663251788792368358759162236719345569651645857701665741138162413759301949849023151452645403652617604754853207169044254452515502465902989249602789564758582789994863143925771661387314649578678423309155241858899408819717171951138688053498615102066366818301987289792101604640693188392358498546676775979043934410882273974694118196233312727666773455719119279435116588698988163287705691678874357432148864516177460562021184791571545378677152294544988831216688065211606672409518228305025283578643272793483073406682459763478608549694129526994981620693362726522426771342023852267172422018156485073075897262230465283031096334806552186216356362811379706141954193827026891237383327421929337187714575689038987523192177547487108624679580838713492745897640655804847425533803591746111306544042333760125916661247147954077838553483455332266180792754536407039168658713443148503878831351798173106756189363426585074358332557875438790094722717000414159471756715379103522611781087081682610571206199010627783978430908220780575973892192077583741549706573281443758552272136067258267018165989836749129531969406351214054716770192290046677449910232482487442136921363534003489664301349465710419170865500701794611064954155926903675613701150123318187533846980184024699086721152492377137874617388552131836044706789241651072066354836410827049715738493748279698336587969341918949835888942724334826032156949396033995268529286393812933673902752876980582248927950085906181546485126634785035092515613370803648503939519287192197182707494598240072860544266016297626089699228733282392648128475676842995905173122848935795709295487793891813899367717053403434043344889230107698589586022747688709767105102014161250666030589398127117893655468498775160373447142095497292681411290351042341837159963662572279912738754456475992119911953394190128788699429917214523488125918070762241523815824730643746895102001746022918283137537428273873460595954302044809802903243104613124740056413406473221586825972861290300021665971419081032687965652931906804934143827585850219864453984486316742971279037431382263992072419330233771881157296954658601122950468774047019276800122909767313682990729598385285317189202030169376664424239383053409918541373707417891833825303003849337523086923635072139186784310914849649410700887455918056205325098546238342686695011912224935526954428445619896217992635912474458913603754324284581446340111618817270308249632757122992628266484564687274247058553723297716396967058060705895550239694411190122648717226833434756744147978437965241438695506680065551513297046347113774122469977352917425665870673591318644688995381337857028300641589614052053578084525324761092675935310572791811091010869811791554117636164060758931248173871296524884968764578852980618304012570545570179910341406741647562816551478692485916527423257465677176777381216478088768294534128603796829202901712901574159166599480279726614278623413551880574618039650011865541658162762888697867155144180695277182876698651167395062597629839924296082187447418953103450157132692804775554215450742808851758853807745926200794787474031503916194310835048685381771757551476140288414235699913358946098147829877295952498359827022847473617301303642639328863235250036038310672519185302488879293387554516036496150209671581893456711469774618343680984254400499086261785117771232968738871016523283941280165559640076633904407643316764816084480891197650213390079990633639902264400925480572112236923972405422768294256381333164484975211291832440353707936146506840272567756917629)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [105503954432,105504413185,105504937474,105506575875,475112864947218479671547397,475123491568991181428037127,106578023944,106580186633,484794307758040261008233995,489619974782594029768021517,489630601404366731524511247,109799249424,109798921745,109798987282,6302322142054135332880434634072097699734212773505542690324,6302322142054135332880434634072097697668177437250072909333,6302322142054135332880434634072104954764869987177355056662,6302322142054135332880434634072097698848769057967484212759,6302322142054135332880434634072097699143916963146837038616,6302322142054135332880434634072114626171426904210752706073,6302322142054135332880434634072097697963325342429425735194,6302322142054135332880434634072097687633022551566417434139,51629113434176155174453211450436617488881592635563477359171102,6302322142054135332883093252382386035793755006992005764640,51628770155175001215348939180702535819622396002663852762502690,30255578934535570724388,34682797512225863112229,4863988760683451944,93910044675688645365388578425423341975768315237931,93910044675688645365378659189073403943389851063854,37339633152164432025136,1198451700629332496592531134006,2505892906980683546669371758135,2505892906980683557664488035896,276876482852898319552910905,35420883269812655396411,307094608108371947340666428,307094610216060972338845245,6302196416374713408172750872726430590829149949618996680257,3723878398533530386369204688453,3070237586602510439716138194502,51628083471447013875215686957473026814007198864280248334456393,302264663006639271734515276,30506962616218127946426125511300686,2476148492572930182314990343759,3819512132756706897,2416735833167861145145346496082,2525695107773648276458404779603,2416739461273719756116578145876,37487134910811498944085,51628794684087140883255265985580917940328453933268343712945751,37488252071820866033241,51628622945798916973485427357521750181869241269533063897192026,26043881732822558899625518589285979,459424427603199320989242972,388083340809480362934343262,28383135627484355588541787060276570105408512839863477368317994585565959775,270825064199759061132023393,308308406480720952520775266,3773396000105323926129932506723,2228560484715800079741590738532,3464754698255639559863067569134540361226294503553055739728864572905064,51628794684087140883255265985580917933073423276054671900579434,37192960029468036306540,286545674791597047582168686,249913038346299138246847887147439756913,167502525477800362327216208234809529972,3464738239393147059135948685716815619454501090325389302094709663241846,2416735833167915194939288753783,2416739461273719753907621893754,696978715322273227600782983254887592302204,2476164203885642158507327035005,2179039251643550627919248627326,308312391481982578569746047,3723878398533314149815147075200,34978161647371867461249,2198811229143595156785464645251,270826835087190140470204037,290175256011325970941253255,696981374102783355927101626065837685741192,696982703574168056086794574960264981517961,308312391481967185406957194,166172485670591416561271010844742588043,1399409259918295420372155219907279434946189,16950613574683404086865992612748328347095570062,277154422952952319775224271699651991186,250569863037254002317148130494045099667,10170294133399294109311005329875657360950990513,2387033735443474937917381449396,91546621626,85080409565402373451361176314947868355,2069153403604909313644324564816465576990404,25151386309447765522154606459918021,28883389355890008650011861386041031,102285612745,25151356591633120091309052928169674,277153449228916991009379161167478527692,3842681951956134581177951196878,460609592719251970575701711,24989077562165678022353925388539600,4159633292952730481638818846417,6302196418201679690495580684660658823771941296895417423575,36601709328421623699161,3060328028448395935792596391643,307100218566825491315857117,26043881727984345999176293940336355,27599608148458812937957,19148892559436573398894741836928742,3050424501049698372588841572072,2832520458062155433599218325226,3763492480381246525530747344622,26043881727981984815934859117729531,22392978635996709780170508754622205,1125473186273193690495435806302118689965776031868655361,83086567542033778560863185592665511686,3733781917667456045622029195016,2069121502376488532258625379062502541661963,51628598500707185432618694987354429929133160036600186573985549,295011108088942715088803599,3763492480381354743863736440592,696982703249649489134464017534816590239505,30587022593430725945529299947525906,295012731672674566862411539,270826244232986211777189653,2179005401573027461312218011415,295010370201160965587343130,85080409585200949090504828480282990371,297428516934256610371114788,28383297429953503834174241230729307515621491890670783757496139968612177701,276876482852898336196400955,3464711907703981736257742886249496332317481931520635703755941052979004,24096770406033785638477357816878913,36455018197933184128835,6302322136938344329891001263131481566802093460885926614852,25962752096817538851017280992876360,277154422952952319775224271699652515658,32764840562511371802448,696982703574217583366856150860193460918097,25962752021863400093072131648690002,2179001774795568621825156585299,24339961177119318538449313496078165,276876335278945732292908888,34978918342278345529178,19797899952564673418709661704132444,2476109802076023400422259464029,25962752060549764262578405214033759,696978715322273238481558189741706977777505,5709671412658179197272943989601627464210356067,13203043050516456731780579735784010834057926502,14317775396168736609713656906336584863557293948,3783299521305176813237878626173,28042438110221288937343,4120019202840044132796371834752,3060342529211758617482721499009,5397395620408969733193057233077596967095441305,1747775316915128980677936634074284507207594,696978715159984189434856885181354175928237,168822178809387606603971444087015479215,3733781917667420008022474758065,28383162633512784452424009375577810297822312902627189137855081414485383090,67797605706495997293460516603259197364,3783299521305176784648696469429,85080734113695610434880810926968805304,51628794684087140883255265985580917933061322085832732775323578,276876482852898333780481979,461828554846816746537981885,502932032605588156948682686,304684728399065841694840768,1238086335986491268133580740545,691536856231969060364920366684918390986691,25962752021863400093087530717976516,305895130084535885419648966,6302196416374713408172750872726430590829149962813136213959,454574999820996384031807433,167500902667128020416826783050263828428,102820190157,3763492480676610735434146158542,3050424501049698372593137063888,2080011867345974132072969990744461946951634,4050661917871631396599383660500,3050424501049698372587767830485,18243686561002328203015378067816971579464816601,18243686561005654557808087485114705637470836698,388084079850297963568535515,85080734004727866412416634278225385437,696981372966780223431342817348940668377055,24989077562165678022353925388408800,24989077562165678022358324240226273,3763488853161210035830299432931,295012731618629172311758820,4169524714710469279939035863013,3464762926983458011689515840222642974390605414146072829720468011653099,25962742176372263129399068762052589,51628524928949698583166735257961074481225618377400757303678958,51628990855490454453275261874598197874805768612132808885049328,10304662541230549831941871387678708,261155133526676654541412342,24340010752750362402902629859858424,74445774203715787254945616538280204281,51629064445197372680346694469208896443988715797623322182981627,658861770069454310715328574237959507875837,2416716488878863553430177355775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 943731735417538196527853984859910926829445836368899051799067007661451979507696877786693607364401624934937371472973062295917192575640972701786563539205072986901456373637952308500629166991058717420472491874626786018035273093314915132799750145697096605891280126823675161376548922961765000257184297737256521228138160897529462349895904601270261790001576151186384990826612783185485453261063316281752675563238515572873882464244480814838596188436098919074339559170826001447588868552886129788304510096979514210000268552443888453443059792291565699501787015898174878408096095996733988959471631507883980518425501390103884074019368743865939908817943346523780803003353909105570196035891981936721674633182356812230607714564553618407580262035202869281875647359910480290510386711921525048027020909127217671354973469361911144394756795504420540128239400827270601766304019034774247101358547617491944126844816381517894434676578061782089966568068362867574814275394924880712339929558600399181307937436976434492358528306381822805185644696341124973280862112169870389334749311583087014662967275404975962241708124334868853175130173101270111702434307887316115123881054418445747516589237431957341479884701514211312900633936330341084203667515794680139303728087101192006570550726919426733808085515202882734423130545346864840448291276011340971709626573846338929668356868809609849400325246357366270429440713175859723422194406852932403018019198428686135132634500656990978300567189452951963443216011457472652992399149443860203845530029592133611344542929436065295238349835237602956735935640484231958797898160509387606247063100510008406960009688615722917795213858205228804790010356101657699272676069342528998612216298807589339215205970764384945890175328028657060189313755510833362337954115029623718914881231547585336970993071980333185876900539241694648645683871418435804445442820878274666133269839953693060875857037202815320717741734602085716834957027135460578972347375809332172656358973923230197376583489459794288254146934125973856871919332095877134969412161104372255029880529824708819504651857744075068430949333849185327123674540007773055134970168616028645512533325315855248916911347454017976373039866959118154466231455211342469581643668638505827048013964709392630722671328470345321105853474445928167373194093142756878436782048818788602538963174964258411470049503253771867547808816209929387787091149873869830734070770743630263041017404651912815553951407798007741304936961042210678666004302120374913425647376569639722548963619806761521828932999429949071169809689646204477120957670541898325647376461072833979503002223847906671226537281233125147544577857859390385069851623829955594230554535722528178607774739173048317262764836853475961819447925104985111304527617397184914967751261460368638462463978448483972349749803758070696850002906867915526871988369014082200787181241693578069511777394476650320353932790046246503714014257142228334490890524071977048380615263207112204554442172703342216062321369971747937180577606068121479315568456928740566406372924296737747160204162074903341765495671538862100611207734610465095156180731639155482459064324579332154594815558042969744452461094400384671706876615029284035173906044814512636851875383611205020626674867048068590917089310444604757795664849653777639760614523125559053061085926861752737596954243271301392367991203694855967223615138787818138012229416611689748640125918601603825317582109957067993251898313333720903885436906360824557638367047073937086305884839025178943349681718123183796200738139225908359292324499895905457686141560395420879549042461657540663292979770321479520904600126629792833733134)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5709671416650001251754816520731342320740636673,374785156793719442013100036,10385792168764824173152388099905543,3070240004454149668973682399240,3763492480676610709049088317449,3723877189608053051911195858960,696975391846130435672271264922239427549202,2227012519653604516969650643044061765900307,290175846811524091260213269,295009779797257610433042455,25962752096817538851015077942564889,374183153098463745821511475211967241250153042697918493,3464749760737459655137983974733046338790343820449465477407314212591650,577178715886279451109385750502753301633060,3763491271455481086042254514215,85080734143402538254627158878934439982,85080896402679367025142574303210149935,454574557099165003281635379,3050435381382074904257051629620,3050435381382074908655903447093,2466267935355065087440246282295,28558900518836120726619945607927865,5709649609331364317484795047654022818803423293,3070233959825051595825124317246,305895129976429699126925375,51627593042941652239751175150105224878515058853334919673059393,217632326569434120623265858,5709671412660369727223117164495756429138106440,44214974365898902536844484252674918008472383723594,696978712887878942432932536411244400220235,5709649621959030277442704766348045897815595084,5709649609331364317484795047924269582771230797,2416735833167915194939288623183,44214974365894249751705042562472903095274088568914,64481527938966921497869624522338571712732813491945415402264676,17039446328262478808116511819330506884757198949,1747775317402065271117677949745274446714988,5709682287072412713669700215611147825574090862,696975387951878086046353784803643553519728,5709682301693920647491898338134494794155169906,696982700328477381936731238784849287092340,4120019202840080170391631829109,3050406367162404153156858976374,28383337896205996949264681308301959232493740687252518445265029135884130423,24015403015424706445376282373134456,3050387024349290319090063022201,3050387024349290319090063153275,220051063652389912952739964,262368634679266714182948989,43204940494870398008804077116720978047,3070244839271966386558696986752,1938474340153056681988588876679491552417922,28558890586300848794977315641628803,1361275700532760972760074446187065226434695,9087618902005669670419954672146569,696982702843496172789538371354309520529547,2466271568626570575564973414540,302264220284781517201021069,422945697718706586699607667752242661975379605220728318081226807439,25962742176372263129407868882131088,25962742176372263129407868882032785,2003805897119490486601946643012169627080852,37487819466748268157078,37488107906035924113561,51628990831538268513181191430117966557895956930836864968202395,35049241881443712377145271124760732,615300976753017211059428764651775691266206,27452033929766116104351,16950254236503935526301952709224730419492755616,3070232750013770233668269217954,213351479155266679680882796648219744424,25962752094399687139728229582411945,769322413067005496316766864580372141836060759849998506,295010370201167567222085803,422938465001627131908473564027188291621491003755538195588182218925,74445774203715786664649797383481399471,16414045439516299805913073099222574590314289334,10385831803406085208803622436247735,3723878398533872664338930374841,264782501767774641478080701,51629088935206531550205489299971124311713901137026842409343167,422945697326363778974824894642278934255435005346166828074897021158,310731423983107889223964903,422945696688734874072494745638666705570415159917350490514711157023,3070196483124643542324197759265,17931749874120247487606912100473132,168832239736364998137870554615590394158,168829075640829777483482938736777140530,898430529405331780548812094189337383967045,28383405307584567126739219939961828128716985648932379843576960928607148359,10385792160306032874741118528526669,28383270479881270343452687665528968503774807206452729200818002026655160654,307104497797187597275830607,307094018911444295491426640,769333741845675240230737375889788331577372654865652062,93912810283895904078665254488929132343564648749408,307092838319823575932377441,3464771153301237258920491508454399943361543022711994246666841096493416,28383405238469559216891483173047907407076696610474512157020452243383818676,28383405238472973984764441647297416877785917455022027619154832682640513484,307095052775991481833691597,28383405305945089298269681358868724425956462550342074670161540977827912154,1904778086533547372726171205640884142153998093924146594680106181397758264803990014,760352446455627644885905532392446813241076585271400959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8353584289800050571273895816465219928986865931950568890717096844117621923994086898042059542807123308699523221452264042796873512774240501028564159418027641586261311543994273279543329178631709974321854640468595372202698912091728537776106098653631245978394667367311151371667305250868918680996322912046333484916206918951565481019130895684259807175377271915652075750422235480762648261701982702354230310015283990776596075799512833347647465329051811087531165562257041563458864304070420073751248203052049709526672636396208893253060709508329375057670984970941702752665132384000224842185851866780239406070537375202235376206678281407290163379974415989558935595431426301330259403908237279544113287739192725534328867751836813237603379853275953897202546904749704521100528873933964919280035768555816263198255560013099894375947037882354619809283794547407940706082626558668832660289624950526709040817047461943813143043110734285083381072391128596870554144912123143836387606479053413574496487524984471872946315935961794684065097603674457724694168039517066359806206347273816490744641399244215160082804831068916047743936600063950999949412069541064285126685944568975000435992273173711608283046230667526506587020316636710861054934971217239162384443725533398002612075023231357728723335402000007246143582179618706245369630439855983139361881427516168663081999741934192961598266473134769898832386419879653318127062196352611835132024559627310720658284390041663042327657315600535268817495131993665311934480319599657599592329725291628242180600068940789169939453779093662440147562090357013689821195874536343064351592544841779295324137754376700054709631982300876470269952215734161712854921104996334300212138158139324236834665767487888727983737527029900637539715276320327485757852229698231038858023529743196134148524682934199577919654566620482052715687057835688166482501200341336580964003145447710072077710306521082123466689548890887194041131835231076134327695764558096501155746963234987254117121482728091869659742576722958465630043043244640868191532102477106746749116380895014094482342781337669007689836487848718482159763442496160460077620410657759486108774436845813300906200040549784284908058670224090130143177339884308699324440313999404686258751339447738442731064827745590542624220183360098116959190257238152222422802147976362388161619106116951873878822613345941658589275571555152609283877810705657174776094461899127924502503222803190421834664899419424033486657545764730984490703567992542640591798319674300629197632558784582515112466689435069381927961724001966623555635970933719549830901896218100945894223940797925044748332772582275933642412681695268494827358251434122417624202982303171684693278326084539457026311972551372240007572974338929185390116643207422030932608671089593796032074086994475640014758073580011180364042699705940294743344412625156271825018568235659470292402952589211703034400779708546745821651075454955098756256977791354956648180768723990310729306349695313384308073890412770192052427533773814362033280931225448901874423684949502805874165861446763268369049896210666149965365810483920060902056967999689793206231460094376620268292946991052427070951270881474773943234909361167408085167506585729295516551501542)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307094019776269566512962298,51629113365324081307677581254476588676827376668379107307068322,5709622378101785280891730205111454588527221667,2991069870379082700797845642158,93912810125989598975211688236987310603554669239218,4549776740750834767195380836799654388824153011,10884026937243897532069148304843139424945576888,10225570579179892394877256089909685884118452108812257663934,51024917692604920811448973928963593680773347535162531084049349,28383405273028971422999880096432415720400048150244769293864604031216032726,51024917722545609710571769913422233572207303448522259130522591,51024917641710683830035405499394545172316650455722783903652834,3723878398533602450560311925731,33832931106344438338090209948113895,316485544173352957534178826366062239009521876491721869017518476131576706636297319547484562760750663429699243940256767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8820398011609974304438593326088178285835397346004159319816756913765001615878783799835852160396944942208291835794510321981601838103894884120534265264998111800780534503593458443567080231665579445706822553380305339309803372532589594934978692301573564013410358053708315384455376298559349949717401478664907539695522190222316969525572909952431966155922363479396450043765475789587254019898262961276979281023333296852519163323365078257287078854782963340798565335799217148060091753729898750313600007767027669545142689756304768487967307144115581417752171595304431398983997694771310088954509134521916666464845235155586110227575915132055721797215125271925404598366287942766164623520453827673941533311773911346508303742017936930922486614132068822177034338848392877794980471994887736530235668354436814916182912017289310714912144254740342167206404049603814728062375153803709802175340147568096915829372454391321346248486289337926420197902687151870729608876595565216477622063961684072434544272539377507308944288246071228561415180605575577500969210709866124128086579915290200323373179351105437974948814053921652038467438777344631981982592246851923630359389441084541774777157423614688873357867643223585267069478140476353584103261603649696118904193847322590002168932738072478534119814553421118479326805449915759252374838341814329333842780467734409647771142248557647261597113802220394046844593620809770323445415032373738239649195114758620486906777542710442879258396660507701076318358877781532289801111246382686057403248415228284915085615182573120324015142789822479987097120770815439882025509553276658326976561118367760914146538117732365730960873300153451053601627052009854752986776137102322983868805616285555323050774277159662382114492342344819175928312793756216789580646911816241420210020862280663276576604006961298502045343073600294804839053420523551257285025560087275789173674393464238754019803830426375035682234273914214696368572867439772701077096614578524280802036786967437732223033555508393539028394440834803144064241693855341023139383831156673504735034747511106520061533990997909362741586240276517601226728467642365818986815046759373826498610611014717541161521030417616611431385098171564090452564676742792347433914266453517065627621150856060333731257270503444731784641117244471918469139552460149064493647152147746074292071374177634293682333496475702668539300320005485330397865369398063447610634070357864923857878855202177282354533820172804578460785346481089938650316728368349109877935059551651541461515272242743018273184676134988082121927081809510392177411783403462346266021419226661559414006879572184642612552642504774924968036414066367164692608629422342161810103472188033014704844751327064206298389536237284637264573199421090654876336765865792995019885138011760555455869584421612220045467530275483423267640122109262783551604523253)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307104349142302925967629423,205376111180557190199366586613709806870,6302382002603037269003610992898858948841666996490019839356,277153205770623905612335743204943076735,24988770503469386293974805406064001,28383337892913380823006259689356616190522656785180701241986323154921102722,228514579479236195154271619,3644650234838800546445638770053,30505982130228099259251362005556614,696981374021623979145520266242244528086412,308312391481989175639514509,469077976774987722344504718,10142324010852117916111627854060947,124241020251881724878482384709882280823702773996952,196735561181581219042491285537764318618,3723878398533818590357076352412,3723878398533872664346716020126,253907698650631610280138872415893888417,4549776740750834836536948293493531763521232291,205375867702510262222590531748359708072,2179001770811017847711100738985,3050424500459348492647939055019,11240925980013503218321963761919383343251365329,36602663981589582618068,1350399953906351003008143738521060515814910,18779296459034398124533583167080369623751499263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 15758252803944584476979786931556906338485776076178582831373643946108680364864709568817345664199160161672071805389771201261606792731094381491098662800781589563929429421130103857675377756579719763896378618213386908893562452945461472867057912962762075238680403674074910029581050809818917579928085069124655285580657651166808609879360641103083717545669788514731800329822627305414758212277774120037777664434102290412891771084533173185796763983259921626714319282156493571292569011166146900549417306779215029835682611058639509439721516616468483033635568475455594197631119841063755164350940390598882237518992967941695168137004998304833041270852200308868431625675350626711425233551437630691052005967603221184377874447388625887312191169541514313096388239198168799989614412759250452324407994165562785742042520785902526722378962396686593903881070820001988387519485003067248960448126371171358534144143074981793396077313741506052326420930332388598171337641631987432164286201961550763175339000401104780320450750418824492713913845828895230032390672695144955567615715395247177806753960315845196103471058733139890458476957828728488698171074940878597816603017700967671363609188631897797029120022040316038667330554854362191737510817667329751008366570640583705623712056227983957549042782228213059811598157216398805321558080089891981074868885628054306679705449492718660004312278581996692381955157861836374639890789788344143965740239617746766480947131403169280458314696099744010626373438901267523349607585199247597245590320573766472531538648478658662657545629476190962448675048388694484147904332353282812365910844625590877130429575001729497532543355495748909299762905198537282671445748059357545094009256019397530218520412680468220851016809498415748343391532573654629824735524488022998071657624144318377851647791776429921558120388833169809064211485559729448581725926260120386774773522102713787463280297540733518336479986767301543404090386681247224350330683353002735995167466729131927301603531088273623514763940094068970965908870768235861883511479335672166753380197472583032613988529784022620712758396219209990194048018821751633370983296127584465271321290868287380006620442385038733531712691423289653758187299569775797647271481379887710093608494693369312387526550623274430145681714479435348239405670494616785533563279512868683012179571494248552594042701569746991067805009232453345253646696407129315883356531329733507695687324051223046451527284493174088994002960615993969556739807579144542564992036396935421071731013446841705385388138670956288063113437840704936158259379901432720957932967505974155330687198803349300264313758034455001892350855137175024767293499254216520804212414057675470586499153435318929817297956442345764069107246454565943033809530172703270267228055914941825075804047076795068620712844424476526877450353234948830932180984443768579298104408063187941685996456907888775224736392428155752301744)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962752021863400093087526422355461,1633553424954927371564205739463043518438920,3138925056327962053575500229725352703360107292827834457632,362693684952237913229598242,444903593119979562163772964,3882326258719940343936451812902,1862054061462415769924861599272,37192960029470452227626,3050406367162404153155515981355,304682366351142062699191853,37488324131594596032049,307093723817705459116809779,307098446184188333862723124,6302373020579349669830920511219862697634121480877037100597,37635645810052944600630,35421856179289668886071,37340443892473248226872,51627593042941652239751175149375008615182027302861822661795388,422944090486426177749676153734343305557422209777869714902626901565,442483380261466868974722622,305895129976440694243204671,276876482798848542256012864,454574999820961199659195969,302264220284781502705278530,151133585935835589569191491,459410555597586292834475588,372357417537512892522470981,459410555597559907776634438,302264662988605082016063047,454574999820965605759786568,1267801733813949090692437679689,1238086335987392014447333908042,3525804362961725590651708677707,2268179400643084937144448982604,3783298311641415384663353433678,24015492193048044501874462109605457,10304702129925102784113584255573586,10304553583165017528449757380320851,33832327020622881016240913838644821,10142403264408420234480365308223062,20608176124192823071773857920720471,10142413167922388783507020992388697,25070296340730316931745904729923163,84415876746671973370733302711711669852,170826325554774173964777024070156426845,252582202588480234453816423091140697694,85080409565416877166995646704291880543,80427868191265308566993721445680717409,85080409565427757499354152972433268322,253907698650631607918955630976775790179,83085512698250258351621328679371316836,84416120145504035689041153405901119088,236630168396478300087043061359214993009,146232849007118906576016459992380612210,70456386216586847059251190246918004339,85080896343200216404954926920842092148,213351479175056795790732156204454551157,85080896036191086662180618744785313398,85080733846238899944036504130804293247,2052663664323876836022251746954880496639616,696981374102783355927101626057038639701634,696982702843496172789390761326740383604355,15612209517943605191394862202922440310777486981,15612209523925131172426983630989572082039037574,305890702577699229794442892,37045548195469024042638,26861702229166036557455,9317956058758073430759218042018397655946250032988809207446,5709453598047630196519314090189965456724237975,76337109623497718657709129788471994581515032386769010393489049,2416744297419774144188359548570,26861594155955160850076,2416735833167915199338140573341,305886274782577209818128031,372373504827760416759914145,2505892904176598281485359750819,2505862675570295097027421445799,26861594155955160850089,696978714916070380360382073191302124805803,696982703574187846202461666431055875579566,84415146312492507355898273542662561457,691534862065506381993547226121776928300723,27452034198048295460532,37488107697126567354040,37488324114002409987773,10385792179645156549684050672262847,3464738238990774982032061054855420535936786997269096043994916727332546,26861702106004627693251,37488252056408372059844,10142403264408420504685349713518283,51628500415006259666090751385094542786270229897541324413116108,696982698705854903083654755735878830333645,24989077512599129068293976579415758,3070244840157428127491186433743,10304702164991035156725125017771728,3464769506792147506614045254975457703302679344985376501470856041766612,430393531643407235837730518,19797890041790804217986280237178585,1267796893830737750308275658458,3070233967941727076852239113947,691528875508913310793031386910261880495839,10385851542738602906435041685708516,2525695107773648283055474548453,308311653576219420471172839,10385851611655196043942966307626728,3783299521305050719057461845738,37340209683300512243442,2505855422014891020492617424627,696978714916476429529413804364936370364149,308308849382854663074553590,24340129601038762897482166049316599,3763492480381246611295070232312,3763488851832612105955277446905,307093723763539117212081914,10385792183276066169276841876659965,2505885649293406934004113481470,3464762924773967288589236276886056349692073529543936288265237261754111,631635859755516942799583328910709858901762,1197934844983480790348695737090046016691974,4107678716832423688,32322569069099636367113,36601582976923270946571,3819448340680711949,37488252021223999971090,22433835080338885353236,81853548034146537164906132677528591316206136336152,28383337869867477757737449970121562566933954158069730302158197107799138073,307094019776339935257141019,270825949751560991858007837,35420883269812655267615,270830672550512580965900064,307094019776269566512963362,19554580372846190014905901355573028,291385954105731089848114983,10385831735698269488255826411167528,2832519253416520878227651764010,5709682301697571530745411503067556399972753196,85080734143406172115689785660422922031,85080896432393562271902303833058975538,46773717464511158394721261399979636542615818280763,85078462147038648756967722251363065662,25962752060549764262578407898849087,8118418683455551148594842659000388685638147906,3050356800613450073411470663492,3050424501049698372592063323974,10304702097283367658654854294576972,1693330138695022187753662765638481763606359,3842681952546502449131768651608,10304702164991035156725125017739097,4248764971648702732980424548186,305895130102515090966093661,4278471909355921905637561999199,20527908196028086056361049107079020,3050387024349290323488914841453,20852119730883443278916752758906737,422933242403943432882369598295215457054764667108104586256767557490,7133802972878184307,224883374315408254658486132,6302379024063235660957395469346996561707950770800561528696,253907698650631609837525103239092182905,175073382624694693203218353991956906846391629414936481982013975105705228965215445006294910,3070244840157428127488770416512,2991036020456133491182028398465,7871666426511208065882136178876950381463729505679497797510,3050406367162404153156858847111,29856974723799454220641849069543315,28382434629375283361345828924896956178540212304505201432484096486093823893,3723878398533872686337485447063,3644650234838854561046080102297,37931064005960353718170,45749042318667342389148,3464762924773918203834232894227918509640455737397667054028165683126174,24015403058946036005546125238116256,24015403058946036131662312263229345,3783299521305122741461758975907,2466271568626570575566047322022,3050356800613450073412544405415,295010370147117773816504233,473917517606792294112370602,25070177490018751505058565048180651,26043881727983903277318524911263662,3723878398533530359980925165487,51627347837666606813220019137040983537301074882115031674331056,1257893376614985299336512184247,51627347837666607526849318649415292888933196456564614265708472,51627347837666607526805758518197418906756876193128243993386937,143603999441815153564401099577179187469601095163834,142142497804484250646197414744462904449945162620859,146527002716476959400808469242611753508912960249788,147988504353807862319012154075328036528568892792765,149084630581806039508071016439873729135710605451198,144700125669813330753459961941724880076742807822271,142142497804484250646603513484471384792344925872064,143603999441815153564807198317187667812000858415041,149450005991138765237215838908044319548224825335746,145065501079146056482604784409895470489257027706819,422931233486164855803286635933867053237693912666202117600939548612,528258590247944806140431786228007427584085215668844468864857350085,673073237361243726457152889033151795086850723162285404754259681222,51627347837666607705277058309467736636539025339410295499661255,1224294449079408764826193017402539925504203532863217608,673073237361243726457152889057078304698788991123217112775193206730,51627347837666608374424638175520860709093879778355287869824971,28382434629375283189649452914726982972513655033018948040984992538939236300,232508904483842320693175432094175590589466136580381425298581609209851138940879,6302166484090162106079144797170679793918631876450179129296,6302166484090162193198074596913502843493278687865017147346,769307432139912366464739196635613208535117971542220755,51627347837666607705342400500095956698410658942475557440528340,51627347837666607526805758518197418906756876283187042401263573,51627347837666608552808837645047353678409881312338022303473622,290413231225086396619010927766193728681566213901678078103875564354019247988695,388084079742191779422969816,422931233486164857995449954297599949059273132746189327856002342874,56377825827973983313883,3723877189607782855722345996252,3464738233366246603890889916017647402814722941783039080623569279393757,1198462580961709028253224443871,25151386313074542980998493984038880,51627347837666607526849318648847187344787927565593877156143074,2109703727635435256167126376425,422931233486164855802796079442489535695328671393138200901912305642,696978715322273227601225777172449145659371,25962752096824622490822376517246957,302259202175828141595271150,32765309057824266592240,3723877189608089100496201883633,224887062078755809370218482,422931233486164857995539271615928462035652025277595669024737533940,85080896283817785163665322033730822133,85080896194647411690709293932947185654,643803781651498107510304055287,31732093114755835895800,51627347837666606813111115486372660766835668794453997463412730,2786653344311260768994108328315538262409693550412175958451436426935109780557144059,4040782583748739252703300100093,19489302038084876378956910273207963331713576401256788207343941181859781514734478761983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 54099582522741778845171615168240834895106999136208034933562666849922189129332189937574604660705932672682593035116410782141913816872804116966287445735948210872641521983652984618437767289619289925276507645327817000897431083306734052797239750683563804473561647200100230022107943831919670535589092322279528113806803176315258650104186462854512391721867043925771082245396625047730252960668374491708534529122936507501039447374262374664549461024695577874993768298841772456933033123155661364055079568579301151146645694961393443564083895101236394274565862066970961127907163228612913498886054767643519926138862160800283075132217699952069381611402472271856911015654840495857357327143831679067002624500565509825750035461124453759100056689987949343326105610909572551781733642741851917646846970440513460428515974016330187657026150284880072764725776534700868809711758016948111045278305419657636082075232235882602225862556725584288939446469147375721128538837562952381373700587894116552363466351732076129180307707000653797635629081819975875543822682885929464753997783886058369482968867726320871949742861005558661860073876674928539770830516588337440443089197891950151522414637797281362608640134333981871252581886356919608063340612539118463035530811206422986471243554177790100670419672860002226815684793519013209371555046356397092218463579149783461956178880809869167293290516154026057993449099134457928018026309853126413187428814532835853072769334716039563434901031940560584677924891762732461573406169713035743111724294583494925225170113291497760555065581588596921650214346420338481441377625513825585293953025634137429345979527264285659793147371139064873786167250265816255335639009102452307178772305926596160782369782353948063825071577164677442341035316140580620280593726640339048299130451262247434427298730683456552878757555752379181660296727698349967730650297511649687398474945118364691113133133906534910301552105865084104091757412538881729294788166912834045138257564878237492936584493379664512329158896421536729689458718941095027955463622335153976149972667067627629955981439281343764910102649515328679719678166124729609562258801542991466854337923425228998970156437560544361526982044797207517203671705822707543977866469410092929678314522171842446226228510715407921042587586139287397155134557875452782305414601421204162090177062817215253559592190461875538878371852697885086546952653644651124531322597616814065780519624071298622279918780906551677434851505502474539814831769722226822349396365755126821988478805887499215083680148525452382308776743747234487480350895137744607858223072841337393689614293173731724812561836728676493552113685281733167770432934811506796091223635368823391737133064171270538941308329554383164767166936552305737125765687605297372089417624909937310059018005127723070002426581210588961975611676516992010560525661931110227609163542240846879355706322660928737345612739985674485325180575958307759552470416933295805897462528528787513662646665110100103483181517025414582904482367550677948535709649997772353358477583974353590087293319982273754092026972975482737152930742816337255970304417110103310205618436935104274693592507622727889776963829478007489495098373668262967209572894270722567222798603407290971372901570103782638886020721925375772865344160605627278140075622970446511798885558653650372291315465797784438632533886909290330927574985044063662538533266644055758754953544003494527585446287015994201174991447096441038646724662273377446212192106841394995367806953516115282691368975344795662111906967148886562167959050078017257155727186347832119134783175769958726770459438548526891508254673301728692811714030876593094930642748254448205218211954022759239408183745695557527241571163904968047763882184059932917473037713732015645476733556843677783195403489320742122191325928453994792293395655946886495856572217807010593855379518822061723495319340)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4327494371311163851899858672988154305206370784544016985298206927822853,1188376584840364494705498473118862945096738767135514631,3070215825937757376390993780748,2525669716493504679048043241488,6302376005695908629498081488604881271121713524581544009748,31436620943808122167318,10705305126484616526375074313528905755924930593,28558900509164714169720502517014564,51627347837666606723908134692250168198274944028602496071114792,15603408449795164537299069038724335883544738330914489774029239265363786014717261324334,28382488552560833108738702423594225834319674969541376756297694210100568128,374784271350003903954624577,20852842771282268052897047068254275,1688005246069837516455199907504471753760841,1747731447442142249252695153014073373892686,25962752060549764262578406019604559,2228560484125450226187356774481,475120244689819433395429475,2466271568626570575577859891302,10385831793732464303987615941828714,30830530399284500387288126004830318,3464741532411204006026189741857564217913309660570312320598545733558383,164838876070127894239472381191668408432,28558900523671824005078462306885745,696981372966463282975253967034955984937074,11329769582750667774235263682735889209768419450,10304672454430092307594128318242939,30992789678531565876379096182628519,252571494337902819915676777259990655145,224886768011729934823006378,51627593042941652239767512026949678672342972342608456834130091,4107678717906165933,257527470606111626542817454,1257898209219372878658545164463,3464749760737459634185895654474458050836415875510741985389258894254258,6302166484090162106079145040559595037738676963817194561717,51627347837666608374381087350521698530334488403264584181489858,696982703574217560394166525173456816283848,3763492480381156550302202994897,232508904483842321296292212990077711938673761264556961598397340545709276864727,3464652664718662519697728946657146688846991554529928759672641848025315,374793864665728548914569458,101951202777884420396002180584773601751806780940531,37635303532075701674230,51627347837666608686711325446541085126797362121031481249702136,37487062960954031448313,34015270649648617006989188574360099497095601289741663039569858615857848570,769333376960844196893888775761316920599025670847504635,37340155633507915407612,36750166096499361030397,151133585719689195734475006,305891440447448977056440576,305891439870876066513068289,372358007833314454061359362,305890112173789270858408195,301054999191141112865399044,153551437575069246501986565,454574852247034997724979462,425564321925098646422987015,2931578636846685117654940918024,2931588309728621241824291496202,422941679564303586673835577985280745991264732990787863786569376011,1267796893239991584389442707724,1257898213499882221279385461005,2387033736919700929538910527758,2971207226689175993126226370831,6302166484090161964504396867314573185705697617445682585872,3070237587045214272090736468241,3169263123504034425896656478482,3179184781248035068031240806675,10304672454427731124352693495111956,10142403258357445366362873000665365,9817855003816565987181850761928982,82162260420073697077289161055344694099318785638718212516552983,10385831768339709429784969992773912,6302166484090161920939613919481654949848529265683345842457,10304583290099183026836451752190234,10304702158946406058651975116923163,10142413171556249846133802480869660,8276074915343749669611879468179741,85080734083956028926590880087207616800,84416120105873029470470410794578518305,85080409535653122159773757137777598754,85080895838114635157125884663571357987,991017905614108252229596493698750240268580,206705258046713362281417404018794930469,84415795567515961472821514555293180198,51628990840523947605210506496652057599912095467009043638559016,1257898211580556124493024370986,92085665628270618364988790198968393921148136235338,3464738238589334722086704242155810533265725334661796030152505107456332,10304583244158525925768669290602830,10385792179651207171816620146729296,6302166484090162051612030501109379667402999868670632829266,1219712913545100159365578365446357834015060,691536855745240747478556471756207105450326,51627347837666608642098943354552210499750333598483534121541976,422931233486164857996074309814985678671267511178137815425745101146,4152254717974684693234523253350271683522372504863516713707566472044892,51627347837666608374337525889589060845947409201654155371028830,528258590247944806140119445137433979901014559976220671821247357282,41966770043204602512296552359042129043492417456848630053031758568911675749,120973865431409695954104157978013639017,26861702297321798934892,1383055099052919267855436436452613795815791,3763488853160777663870545043824,206050948493418188057363598731558297970,307093723817714255209832820,2047303561842684755108614097231221586862455,2525669720921750189604904673656,29856974723800044444341829394276729,212695952657414641418607674908066128252,36601619258610112307582,2060145019782139935793348878719,307094018911444295491428736,212694653870100603540992906598626632065,149555918778703749344625641970375336327,307103758792315214134681992,422931233486164852879971281528980605566669943999540787137745199497,91352238431619235516336379671185828351477145706890,62271963551311838972215104402810247482402209354754741644763532,90623271634455380197392842463533471877095241326991,1742414545682584939680590087007211588428177,696982703249649508479343382827343434719636,3464652664718662519695534597620724941327631569986497475248070420799893,80427868191265308566957683848541905304,85080895838114635157125884663303545242,217632033277260507711709595,1285060426521840917223159052494453521686944,1904761801283174137124207833553780475541730521606084196282670552816595497332810148,3723878398533872721526152503718,6302331121520195093947964077511726835014299670260296753575,2178967920445292723934438007208,19797820712312900958214788008026537,232516304018739830469128138660514744393500491276359847125548327975207914742191,1372167394649112762597458120581828032471472,30911660040108546434440618560201137,28383337874811423714321182199169636770582811048785741129030416559504662965,20122527396584653002398016958931384,224887064150427031392002489,28383351381112830746296635208426790705307073655408680744902064510292238780,224886768498118693773681086,15416493386689754300513593473180097,37488107697127641096642,217632327686460985273098691,3464748112822004806106442726584224977695053538675569538817716001219012,1904773562521570637424504930325822794581236986044447785521296740255849946501390795,1822441189131085194763027259853,422944692965572178783400974340582160454909085739194672414507442641,224882634860178119077437906,2505816732108964670865521418711,15416483474706959009920016862290394,2727367794621754876937240131101684703219180322797450576761331681452044205525508574,29856974723800339592255804840255967,3783299521305122776650426032610,24339961177118580614634365438304739,307093723763662261440520676,51627593042941652239751175149375038323315230931806275628442085,307103759801255671083868647,2525627403647438611418224435688,270830672514492581113635306,85080895838114635157125891260641124843,11463955215387204372999098729959532950688408049,3464772796595715315874260475406796602696882007899554265481364857201139,287133369458513520538153937789320372726,8118418683455551148594845020183630120461279735,1383031172137134184441108010570889343443449,92813472389195790694734163532709917647722769719806,4129919095638926508367939772927]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 91645953527595896006099404971149828779661045909967935545435770815722451302448055189862347375712059108582387952054687772090788526386783511010896072778469187693487357428334174457637326237487259502926539735909121029229693530527769889571178453801013269466484953838490785493737041912888474974634940227870415720282939952502818243241130322193262935706266429007327264818322349567040315989642074215197029027557860594872570833761518491702590879457746110918558874429207960139816332796104075741221693629858762996603733062376043683979610384960064400664247268047149409521525083423449036800698451197920848390985099366132097163585741579013861021452264576821158416299177823604155768179793034000077259348010285111060959530499044834397159255301516019073151251523119091032734802501167829781990346575232585087283126463158158574007272005012666247185654236874804144637322561374035050802157332215666712739889907428998431135657768113579042464986131584493588577201425143843200588862563827252374967201871029762944509361764301340567186151386029767470448116825916972395619030917449187536102609043939990072134877425534853922952249761806173209693226846540260041622515964479207512315921874465836691173451284723885461122911565424016488565869331002240814009688727559789226686994324316002926438540530888377382931358249556085800307303155014482963291867776082004558583325029458228883995879347088439075118807592015665671914807609860419854232330793212909275578886649384245601722552949124058004298797568978430637442912075173718560798030011974597519938307424722097744504808624965533336518492542692007086432760655671204259005104976985598312498755992718018125841472482197014825845871153665236221695648272507697843483871192693207642362861917301758552926449040212167573808123751501562514133307403601225120458578790994644666119510289792994258820051578261477146829945917960523725474715913639019289287728974460997933964056811328120056462584254330935198909446695569026049682315009109028749552926112275270512558029991529967648012873208981350038758761303639960670693750019599071779686828499463867233527068487700262776845002854814191094512683359052943553136629031933697270917335257353299709251115178199422031620584631962292093757134255541529187057202917151344310905803783878239778016374722499407423429127051129622192883603868492347449470704374753144386896743363258608087858957087848896067735973458446471972666789810094732752484859355336474784141108567442141694330607484893896970751183808936642078495268091929153750212268324115333373294089465401025787809167747085810462260037955461546839209476016988447046463941132481477164876300617059907067380132198629129430017688282086743224814102796687736478992682364561981611482055039278734401136270689674779450954369557540827195733565093000658751208739685992089075484464866613437622523695995904817258343416466261348461833145301978641307261186019925086505304816903994727675550223876867781838385522527138730317169236474951636470959962207653500387924783064380707049863551584211519889240509539489846989124068728369850452121594182799979655909018394098343631513533766331061596808723774804732793838313590978605453704563493488845314810200809048843650519813605376852343351954487535236381150404899194014861908898003456363133756252349247436301761203915461438672144138687275653616765982662466283915228360878465834849372168464632129385979033950296008917169243478807802906405591207617432692846587085035987065159212434311545520121442605930175278205876961975805311018984260965483459342793076254013749552132877675959775008801317100404476283742643057786852166723179559667662428)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3819448341754454529,422945897654132980977957731770714401652047956706324390505247711746,10385831803403281015463050269532678,3464652664718662612485910362150158235741960000841949727358276492108296,2505848168460459721477325627944,11463960655253182790748292643637436868294550059,51629113278518191201313529093238996247002608217127789807313513,3464771141448671414854946512930717643970005879530920782149800609227376,85080409535702692103018822832827572851,200059199197423565285722829818145579641,696981373372061950192127880814220390212388,37192959791947214529329,37191878787283050472274,51627347837666608597421219737279656837201019261017506096391000,6302376026888217632274304187602318314010729328907230946191,696941492232277951451603720975364631339989,6302385006354277393341833631041930522853602094956774990827,301058836564314606005330924,276876482852898320895091693,17039446328262478748656704012184616183400801263,760349157943128286136403438690202189066649761775657978,4715990915994742096577700819568832556316469828373092261595922678657507937534546548935916033692189883592418303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27738697617014205393121481483005178268276727153014756513872696549826251631226234295010928336998351681696199223137549724672251719751123756147644145710670556390981798487148822518434310586984906719634035374234645227621101240087011944988311247701318581934885339622245813504596232377806428574321353598067391890711397758249776835399869816492427605030215978481490182149017413055143535077368380143472638302648944166175783890045902148612227314326183725586784604713104100907510547173649343337354550866874756779662662184718901264050690662180260542599193798649784764884015387572867254201370960030578707521169466232856691598319110352478558016145632865136894550972930741909898006231057166604114681860749253754177777516161017276725308068153907231115976874944602351618141153365667270724584877820345305401086113824726546453033022702100068559180344138361490808960345594664190820706718572353769439468959336837309918739699436521373003233919427049412901244592848522874142660443322626981694423965429189905269456135415519037368715862128111720727871559842840161864602399408927817001878132030159319185661139714635488589279460855939601598091207503018412968844904278235113373872000202937616531307643391830743018729815068246772712628438242228183402326867450466038929034847907050702670073145281209311415182210905627817619229945774890579035886408401045812181429808629795180539327646781096399963359824277877999434242447779522915764314193878103936933808839792805664127899340944314300487456380404490838278245185353662777623386350636789128832139662226788988696282219590291713281480872851381020447622511153006419850149775510165142532799958213370256144945940971339896142464756049367514995437195819015695085020631828556029633335402542272900192927094848572676573645866677076868250587314984433720913449143456816315782153038108452407857173594666661909211948594977635984344694622892191655176721692744458798498976692231223900006668043413622040439005272732125194126744948025921746264260814315993996526218769531744035097314108295226372400561131570280809584208701074759160560941086064022789716648995618931237131176549449160189051563598342807901942951895992993953276855808062698195964157628631685013320303983750602564403983419117986216548086640385211100971201602581575930495774770030754883523755592430999569455974331076256939507999091742541324937860327642719321342829352876059262632223989182394747314757117829831752868745839997823061397228054326758821720140799367776949791630550948832038161917803397596421337117507877728279284780571079168470001938444331509019526108781495065941844789370510382647035095421476289244763010997001606841251211389630840734757735412834124662977329345818155492472235742036381092088911606155975736294883051285054850546553049670587288434768529329300171091230392571721832875516333117141332198297786486089916582048861934967748104816857475893097167314715051877070551088895648841741258294289300587326)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [308313423580819617781556510,305893801810869588326655265,93910044675688645365398481947213364543864272364979,5709671410667825758235521492866316734339261879,3723878398533872699523302991296,508512535560090333634438351586733668027001004220629595940785956294,84416119897888222538150001747999335881,24340010744287881575528233358894539,30506011848043778176238358417941964,276877220794718876200478157,425574947808184233476793806,390839825546617116304959801592587209618457722770294919122887057813303145473494,3723878398533656460770491016663,3525789855851890149130914538969,1238086335986581322532868072923,35450833889781054274784601644322968119251337577825804801342190856257611233,51628794684087140883255265985580917949999860490185377110599138,299844891680778949317240291,377257298153073543186713707404547068195575144986644696259759046424250812671471,299846662568260596524951025,696978713942564241822819398456502809273842,295009337021345648611599859,3723878399419406447471489754612,696978713942564244240671073714558177650165,2505885652245102110209297262070,2476169045935141087302552036856,374791650047633387774748153,691536856232048340511687632346929394361850,84415795567535306352132763886609212924,41525085024675536589256088131658300567751681110465807265235764503573112319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 872669044664982695166530767744800161894220573175199844624635236768664435499598820086832580708719565100060451080534322903164016422271495836613746605867191189341523127472405958295953518003055126654821076730551371369062184970805572848846742395485297840859800549336898674619919881376958836557269049712579598521564650835827815638901576502827796271831037971241393009724525178022168672855924689937297057567047323244850458101266041914828335564854411329434266401423624426388222598489819454670152001268390375892715612991239442431370500457564935280424451242749628956437527790615776171654373768306222400667303219308757718861976593634231846316070702304069499917244817294688048555357284490619635596249100274836285461834967270768308053486282746214060220176200369259328535297814500802033965121670509756230993461539717092510479222786149372329158055889250305818468480139661371197448852736166565076927656551083305670582676164803604073912987196673076629217087276449757382452695591117709836754703374859540410687179003726857611390774348323628437538386359352285935573921795775510709577886708598073409363346621119117393028815469856327334133469331967179558137974489555972010931809458557198502304403990557316294408767577349450437672800734574535356851154930174406923828263837144220940611079992877190856821276903246615533880523452134222085112336553813160057856571015888700508221678727324605034472256668348206485886945223199804676240867035340181389180036033682348804106353964449831617960599553846021454657493419342233651136510525535417154909733369400350264277543133705181883649794730577032995620091061926786333683111593964413213636693974634884760582918643261086607965321036578635902733689843926712115901707387992119109994120179986702292487499081289630048739511456006553115185702785921087313616519231326364414234433243018657825977705379755451397908406867676124223445742936478571577789397910750475346903915544260236431015012789687546694360451604757865506898027356511920590363271904173561652592852940758629649968799575414753004337304228872899304271889335577578285234427377426206136952422077721234706323634615209531788271729715533399738670849601088221991913416144176183857314757998379658435739828844360004861940126226433796191029981699652192087479314574217217917065780561853105420388591338520507522427726749706359436772567155399346926491852181154921220373718506517452189327942309184287272923178695614061005925994327344485794944624147977165101171210313741177753269303199537891669758588798249262858040690550398566740583243447965599090059745016381629103625336013712404455192297716987536832668640913565279506889925854506929385497981994181995210935700508253435339124749224311599433376448398470781017762332901585506608215189686648181913150111786409648760751578794616170707157378851145116436848010580314553980112969623153802989065668271490583502783490666329334584938987838048185960922562223971304698848797471126961437248456765)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28382434629375283361363795530970510070368889663862660579130577396101752346,41525058277010006429900728349053446341815996968159680273595417885235422751,17039457217298220089941770164178667458045912608,46773717442720456406283881599269435939670615860786,189998847571065925854772428932285864407860297277617001872226816256780683022805647006770747,46051916278451360252284388110237580388936546736666264797734177893477721661,3464652664718662519697728768136834275635336689480400854018037664392780,33751197348352005741411744967599693,3464652664718662510716069563868171750386031048404142534030566812231249,51627347837666610069357527755440225026279507221925815286802012,2179031993956508213439394653789,10304702164988673973479291074094686,84415795567515961472821507958223414879,51627347837666608597497454286638196812776966387210725920908897,1904712945531636296059225122124995010111548510999525836071206418003693639712319101,3070159005391055660314035693182,33832327020622881016240913838122623,2416735833167969238120587765377,127827432739785916745362694805347382980442386422737995663288697687353702205155541825758860,3050435389646198234879079261837,30832986472322295404128696368670358,25962682755250377431154673724073624,422931233486164858361539178058064569378535868450719993184801203865,28383351361364565979127022038047483892950768938766387938409163813821916826,25962722369331634563323470496048871,11463628500450274092453437948167664562035992322,3050406367900273920504092862234,305895129688128941343549244,37192960029470448068455,34535439787401395218280,30107680711777067640681,3464669120166117500090927676484238723182109554736228929925476744570730,167502525477800362327216208232658151275,81960142453624878766048236132739305307630313982159386179839852,78746266365106898214964311948056980102585907994593800509237101,79750602642768767137178038255770206729162284865708046031300462,78143664598509776861636076163429044126640081871925253195999087,9637101272050692382740119287914740169444922951970643388272,9539021557435275495805185078177120381693323648150892849009,9833260701281526156609987707389979744948121559610144466802,9931340415896943043544921917127599532699720863429895006067,10029420130512359930479856126865219320451320167249645545332,9735180986666109269675053497652359957196522255790393927541,166172485670591416561270988852358981494,45169180348117432831279436230882651676585555359887759360975650005988452215,3464669120166117500090927854911978383234553302342057812771157978523512,82161009709157252550490981394200612996423062073083120147048313,3464669120166117500090927854911978382342057939422558255909761911793530,3464669120166117500090927854977320573862773348497065338928493160081275,78746266365106898214964311949598631409021698325248147729983356,79750602642768767137178038252768132779025907298298279725016957,1047131988947579934201333110087106848072314200097940594687969835292772559493723300582287714174,232510008790227636721622130909844098502012207611235613342718765062126864181119,232514868320699967910669901556857968205777651563203082032320092743408335234944,28382569432400834560744883545780546773278367564177785199049069154572478337,15416493386689754300491601089570690,217631442927400352914777987,3464669120166117500090926873543063406323545335869296275399215180556164,1307904920535859645013028818129487919877399691451351877995360563246386963816537838525642221445,93912542413597389217462656299106605472582007564166,769311085983241382833181787832632101271111608021526472,6302381995660458465884826713534712925847123387479881656315,168830129761531782402603202589810993151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 396981039658682450966469881382169338884133349737529301338804468490865065665208778783765419756346778213260402993909550684538721910665511406136000247517733198826042566895179304145218652745758930529106821871740975514407634276039350024373778735444793396758371638332564173857843047309357438224338190222211395231145666335358661302439569801958772533016823432532773941575920620885834671273523041266705838412131800565686679247352967934000773369213171511173246206989329022064998304288530814873346627515506386199567401668024965319119580783405208801826900643853562401952457546364334835205058141181193793894880817148817297263668888241204418962818826192103092678878984254033265238029412473963328625181581100574721769726977563929245453586555841538883083033602078086249128724488069333684909279671296240768146927862865047933693510565177846480241920146951057552413596027492281380784086270760245932315122858425932630234375053355761170667463875887458410792908875785442938227850250395662783317978638881164468254963734746058343744119496462873131307569983886516006525060764537986504661873224510120306434575277829745496528075344340612891877456736174003203435500521080352749124923574068111036517027598983628203400665235590046938045413787699670364268200646384988980315990851512181920668836433210357190068770733171839579981361653943880066778263715229498810346018523367110723003827529352845940396274277491178032428544305989667862346664937601162154491440254348799351983774963772712359672539719555889130524321103470163645578444474167571255014014716244882186670438332864454513689228084637961803801462428911476145387881566315875169253531855317894513028394177256470761639610067291049277962832433139874939901751089986525685362932567623027593442727349834855024221028967524012374675470844060909555460814184813625131717148357795961627981657760444150500651252016152091875090322082689312393564910878920806660792552584765446230655098415504671510359689862071501100329209601318358758584706130007837360700773764166155270466649502493726859858910249789796717331389001498726656564742008855666356638202718261414262531672190332238677782846485020211941880915051066460661769051711297085686491491425054807012016994575790433956849121036288706715037325305414897933669541855544405013502810114483704535903583754133841816778489043826603837186259802273739110567246000377183060541079099426353823702368891020450561274138236802756838628694150322975791901536933048674202705899743126875260139048643435937121550224409466077843010728541090215695989090629075515491177998029201802584467126186563110729873643307952228766556497511588697176669655002189170921530435219175896998506014772803184935762218556127124519826046206856896884500611460559431676426237320529365521168766606703329537422961719138119498695884086448987607573708128709904898456444902880058628900770247606109557955775631938351511007264966672246022036119939545853193320345317187052903206429806179199225779127279608044182840443101957600890202532703217357928418656735529421369609130568794375819467281721055151019411938702799987851805029772355708268881088401394710750497888146727720713004512725512512228)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11463628500450274092453440014329130195449325638,36602159508052907960392,290413232182184251970169598544122148161670381796819849057378947165637049624704,28382569432400834560744889027259218506278098632904099751970636562634385551,422933242207778015147818319883329435416277513516545091357649283216,3464669120166117500090927854911977053114062154506685243987721929762961,3464669120166117500090927676408006831873932748242996692043907570215058,10004900201858505708746122574797278479049771230551038273683,9612581343396838161006385735846799328043374015272036116628,9735180986666109269675053498018824062732873145046724290709,9539021557435275495805185078543584487229674537407223212182,10004900201858505708746122574836897396600477668223214725273,9710661058012255047941319945624038033345679756763963107482,9637101272050692382740119288320823192531980278899150203036,3464669120166117500090928524059549609062315845610364969788432452987038,4327494373319885465059203739928114778115277417116398813482828927641760,422933242207778015147818341664059698866462665345054364267396081825,232510008790227636721622109950814983603374169830202206903906520361480025680035,3464669120166117500090928523999675865086211296168515686743544150272165,422933242207778015147818341664058806371099745845497502871329351846,1904721992009544800023528422808765044188786183380313991543320219415825933765060776,51627593042941652239723933284186400937026021974204849612695722,4327494373319885465059203739889987204636972112383972994959636693821612,422933242207778015147818341672036202864105656325647015452645566637,422933242207778015147818156533835283496084710168882537813099292846,343791780193948559228188340312360319354672419811050673620046718289443933006000,41966082457606793945103406571436048598376512466185785260440456265510037685,9612581343396838161006385736034989185671359831266492197046,2379065191300214146418563938146399973117852524147308371198588420246520844304525496,422933242207778015147818319869371405546547172588604033069293545657,422933242207778015147818423336479165381591482565722039973399406779,422933242207778015147818423341797781156464911668555658733920856253,34015270666104064461978567817825197447073212535548408135266473987374098623,28382569432400834560744889027080507649695088233954347799422088637838272704,22342596982587893860373835456966898840964784074668891700468878601445461432894756268226,232510008790227636721671257571216864967534616167991221645143568258896210733251,3464669120166117500090928167209539401034956978049045810603217298696388,4165734693316981626291201649389663444031300223833236414618714756131014,232510008790227636721622130912038447532952218470270985585270696752528271321288,290413231359889422170234855731127224622390776252350779787518993609473926506698,159656362370100054322879494400572255844409142022870093654130136371966220759707475784804555,340173277405282428121201747030838866813975375280558576526008925733943723731149,1556470559302246173349322202288858038745152500243747239974746909862964907154623460142561241297,377257298287876568737913094487643333912868310493806029182681791925754211903699,28382569432400834560744889027348421511001164656272717917170721388963539157,3464669120166117500090928747132374360405013460443897704826538906921174,15603482558542191001792745442766100309448888903547770931055902315628238608094913636568,422945496532691981825718342468444937682789977686621021562463365338,232510008790227636721671257571216864967534616167991219226996600978274390419675,30830530399284500837718460707809500,85080895838114635157125880259350735070,2080011867345974132076659447647800379877600,3464669120166117500090927676538691213779439647546048019521794005018849,3464669120166117500090927854944655460804934908157670013564479333083362,422937259798093937665766880311760005623583990921334090340083149031,1257898213499882221278042958056,8607264268588815069923310086036196503589481151119593089259,3464669120166117500090927676538695201787965362992722023810529252813036,28382569432400834560744879525535827163008832703418422740495258462565214446,696970071039894946382862043457019874257135,9710661058012255047941319945693385647202269066368103262464,855683115325745969339791437739836418876349590487110628547784506370594054392875500121289843047733878401364,3169280048465509030704834193750,10304424798714567733427097402386794,769318393937453834343190247293191331398101797147289964,46493628061101403789660606417134357020141578510084677133901236632990558573,754365770239895539016385088199700396180785330228865392,3050356800613450082207563688306,1267729188524026611312438323573,232516745797900955420723832495713881773439615314035823670894361846213502085495,10385554461308428641178211251431852,51629113491050125480503634513446293534729847252607832180435451,35450833906236501729764997037491116294222067888770763997361743978577046012,1904778086644110168317239366835440191679409798353921484349643273023002237539232255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 118931824068426177360127552126560276788378588929969411114092903004098566968863715343944883193188479929500655329660412853674895469657109329671838351138186279933784559417016232430518925406183373994984309887614526507514821050542187992922360193165462101052064386457428751504572583610321875463458382668546318722835745053002189647737660833097432081764836077864126232609951027843110783124080904616627331004488907269360874328783764424606629531919719796709997352074330456031821070496150869942614691453732314399488462251317135117164358659466320641882792167140873444960510995107891622405000192730194520374171805892663650207172148467106448820083437316389312131222258274238578880681043005860329117682896841936660197182917788404390487109228502242975649448072783868194666630236676335147378095014366619013122137475970039734328949351079993801508545755233237568613720363355080179267301070475796895537778271086745978325409567396036712173245534111718225504123474715760620927312486015047898614840445436640244946047453827707979227532578141474348101283535884447679927969565582535466159247504812765246900155749839920083138532338120787270298331418446687967673318277172577461540247709716803369127822248853380120170403866146991788274417785562840478363714699990976245507806174953109297825590385626222017146005293508234818394622501395325797509693318586207745452911748437025749265933275029265380988438280430142878812919528668855473832525233630364793445553873916082354427758315461768249643079257517637021528170525427639386616045405516706268471098947578972503825798209555713235005717686183472038140407727027248869981084555397180939880220637637926196772857219835985042860764927928890396522899434867921723797983269624084112103618007531618818661296974065773094186830298528515854104769154515071403777005730618692506056847912244880849365903201057149701026298032661794106061133242162598761781374694654546526644147136470170023048361773041623060993839246087280231839170117891641927180008228690934115332253765570355899984639378121975929833329032788585200707662753760732954799891231216298447361458677906357836190299545576325681004821363815941569321557855376640754435028231763474619173626822091774885512766613102527532557245075008379562355408044238968556409437631470982878038382510689261033983316085346358814096467425476182301563152047801759711388813400418264737506708902913021422436914745513316865393727441571270573377068415203828169563793016016997609881780579857066095099704067884854075578762062615083817706798460271890390392681624976625964462304538474709584783459315839063485834049090483013585506026227039398953082342575505266356718278695296996328178445519962457695382157587579914979502259067053784993973748222842804663338717262966210847091921918341089992377415479091552333669988651605215879764754880130496035030738798355678445031988706795041505563630758153463219513269826938651492079822504247873156103299402025275321905643623126447349992751902985724229053569836128272991500828777877360813700360495335856561001659281809047166308739487577732101492462696288013061992874044479180486346800916767340621750056718642809918045456407144904026289594073739809897064567526142588351505373721173530)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2179012655275465051884344224360,305894244658825940918250098,6302382017950454770569291322442164827768753716184007092912,25962752021863400093065534578928305,8607264268588815069923310085669732398053130261863262726834,6302381995660458465884826714000249713440033786506121620148,3723878398533602470351252269749,8999583127050482617663046925026294572146584804070771698364,1904721992009544800023528496431408729180783461598990491230925211478818735788927696,2290136865661648923017836091744799950764303804833594037909453618084224553798904536,270826244899466171747707610,270826244899602522196093662,3783299521305050683868794792671,3070215825937757376390993586913,24339961177118580614623372737948386,10385851586260670282324644115524324,6302310167971042274831237546297130969481251545558170249957,6302310167971042274831237546297130967415216209302700468966,6302310167971042274831237546297138224511908759229982616295,6302310167971042274831237546297130968890955735199464598248,34683500108955326229226,34093276356190658505452,30256281531265033841389,37487819466751489387248,36750202129710532733681,51628990840523947605210506496652057591446072954844487181708018,276876482852898336198142707,372364058581574206751156980,276876482906941517497281269,422933242207778015147818445131834344666003196592718140293741062902,280504588657459513487665911,372367600356436358984772344,422933242207778015147818456022195581732671588344518042037018471163,51627593042941652239723928629941304367869611212199631487150844,3723878399419406489252126829309,1257864355311836881521593854718,10385851542738602906428448911436543,3464669120166117500090928836313538531456919950433732736610161723976448,9817855003816565987177447614851841,24421288964529243737228144368986882,10304662541237634246401288803166979,3464669120166117500090928702509091269216692094236235004897716257729286,6302166484090162361982120087333988869715230897522139769607,10385831735698269488255823994956552,51627347837666608642098943350739087781284434756592039227239177,28382569432400834560750885933941821329763965694337384930679588069527825162,85080409416816924345767013384495049483,41525058277012015151513885135600447609127853427802560611031013153343056652,85080734004695224972493117330371521293,6302166484090162187756218670744515132984189395323883301646,2727367795726061262252665461052531372840445414102204331433042875565452213683006223,422945695977621022321160463004237993648682358193566860907153500944,390839825546633571752414781986517983925262634842868468053093063509716664888083,156867727846904408840717657774124083989,3464669120166117500090927854928319911322237695164037551793868766325526,43734587666065012986525615024072228463276375987039188128175456757925325594,3050356800170584100454366063388,28382744688511225481899227135129308981747102811860820029099964077157165857,28383149087711232741496147140355614276207207369027158137687180631310904100,377257298287876568737913094487277958585203352825280339205712626954464599518020,422937862399875501294904997182658469651160414320360334500595805126,1904778987514758477607530833762567276244774793225549842733640770730328103729802186,232516965885356455085076452880831123778261880758936920853253616198422145313785,5783331506002177467827776071443283757628799904238720816794366907034623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 74983402596725812691331992499989899993379043867197244613539215593598701749707307723128921792569116428873520136734929798558552489865793502054491800038713242343099104141939510369247043792035438089731851939480833662348858577486815666606030634619227642130005566192429246248751444111923748555863623485421121376647206431049948949709082860336243407381604007905425115396457969792609084041196298066510369586173713834719522134108546991461342587291372163028799728616410910068500194768531790384317601723967662597682998979293606279777389308685353637937306080425449912730735782511529631539950986231919031692442366202156977777828095145491429378714520918728979820639183808775825708768379634429432201948771944986779447343222409568237300619980905177467173249912873961792819181281381385902232369371785161793311064936575093092073436011982043170551266117261933102576485232503050109907273034858630351820924718941184421278055071455335255410099863635770691992959064238195306787225008239223712155267235802029823744278859847758786516545690746105942618718828122035667536599238442926384002664820226896804780032850099681497282683743302722188382143692943866752597824950580695296975166292908822985082064099162552835680466168973902189796007002889726561742514072577499092384708915376889113730847303306325375911535247300599757240763936606517860484896112618913910060084699280824658999696446412348983921541577140278744743039883316779846487372063218265422358159526764874726427850155127183960923526556148422960476876648506023339755736495285832370725250127751655917667396555247545065618534658337651640925862109136864718039487900721205590812790874376056098688803439779036305360254561240046732348141200715791646174853602320147484404966712379185436230227985681057150576836820925381431810663101115207294296681797460031961913384802063671917654945936434073492498808849517357031061214792749757225346274164401974192395007887374796731999010270880182690645629803246812062668801007797596467969661064011222838807550819901070625690065523164079924103363877505507239064730440793044394312213716250711839495190541774812531433803253278434520718241768781445665814892155566616046937639642671190051193627205834713242752247746856142345633559892305623106247162830759076033518925979343261537766599187014223181107444850190533785030514418487012101330386365043530482012217362739517557438686488218881480489523664137859479815550329385406074243611056695287476369632222025091517713505521920327615540348770708964892672791186718566914161114248165126965823648983117950767019459942102978173727390526517237039349713691426347303891143631016163238293596097812494594168937787894357087099883467271867976088146991816872762477528439670931848304269304194774249338052537707710319739374166266077485508704725941958210370528362139873333115580975976339516437489455261196637494272689299710506456145167542493902371964574069471002226244138310868087739856708671512530692159549193146722110009856412938263029952411540290062769059332325383733624806246501379391194750019706388768136960574932209143520574042844440141676093178001512169585252411975424452910470171476608)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2379065191300214146418563938149396417206662020061618736214862914859538212321012855,104453505288787349772923759489726125351116893370008621648899475875316575880928810061443795527322381450,29856974740725743986933940524133516,183030554481360026504182460063472835305179491385682346230053062829645580397609870919085200,6302196416374713408169424881584631880843458393328568937617,3070244840157428127490381032595,5621571813343116175203220464099615193631295043643034733816469953228008,1257898205234696014747891707119,696981372966463275720961035451447728975114,1047131988947579934201333110101921209902337831448161943218592484710124908586355768756370418970,10142274488417794773575698454850875,51627347837666608642098943350739087781284434774615236245728572,769311085983241382833587753018363109232073968190795112,212686865038479993867570992698153217385,10142165521885649517986879575698794,46051916294906807707264782041814692217665012323965780594435093415273999734,277154422952948685914143639314405404024,3464669120166117500090927676484242711190655085687930771057665179266426,154185806769592401259170289668947940974928578683257777962764573201095684473574982568160636,33832178438796863478068328027958653,51628966188880014218071088144993805843209765147187583915437451,4314014399986408230864989366618162979548484346667370485016219685793166,3783299521305122719464814521748,28383405305935245944443326872777029262859526027231673718253540092067229078,6302337107830901601326317039804801640909548180959992786327,305895129976396709213679000,305895129976414305964141977,2015941199451990557570245329096288199688158407021573698511693767524484787705490846,51627593042941652239723931290344882637090221519551607197183411,1306805263329078405341265764707418041003457,6302259276290975064628591392947447625297514289136844189122,168831428380562143758358758401080995269,36602375933722696134087,769324971676152621439360052038223993820808264627301834,2047303561842684788962079001451373853879756,37192960009647294950862,8118451350562613131021642382566052562879163857,2223440623365261179769284534237849087720349719827498904838874412488102862259826131,430394269459054414750068180,270825949643474600801119714,51629137993018020338156569559464034688094399893490257162972661,51629137993006327879032125340863520566358799179858898406649343]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 78420312284908443601725706871453771820186990061761331828059866498514970272577980544502237700890863816025609892563406527904339930317559741540968201196089315164082756768424709695560332343569062736803453224445371723831278976384491528707510849211309233525947285188224146949409950439177273771206421945965118957624171239031382287877289391254706999059580542756972151130951811067319080254899526630154581467848942254655649356000588396203603145546653192383051731524669822860811073679321572074580066424231462358233879373092897017679777899157857356796384828825615544331032248821554451747037395022756139321109972796250723686577806517288618358681380323834949129704303068595953663310128555165780958943347438639117399270877201431448361346152934438802945513794360173554281297456528854994504217177166065668600506327489648791725292011047111192110858152082348843227541236635742338112413278078737841617374084713237718960390042473891063477892903360471027164938277035339937337582346272416346769389950443357514588659123921027760061820176838819020623544870628236010155066496176250320151043845076792847718241756361574125564503348539861310425356396037445048097632874579691344635250727304089719570851406543088969481682696244050946389974466556826317606946872172417709282887194578094055751525307519725702164811510508992134002420419312949434616086891726016286958733538856639687900253613279158090970547033347070473281003038318665846650429580570335563626112346856789743269717339399772272542870149292807604462780592640485293513866663641028133123039632318259413710400798063832946006483447863359967930968139716516322448578216380833528857899680787673522882783911878485059212567655098887718221602883372965690875597379777641967308375786223764432560053791405974148573700082878566261612577821311459349034457532239566030672834047253133560308237078174045183555034125828017040828282624882694027910881355198926976689214216632454026470874792658678646921037913589197773229264279473562841850162560664746904431964335104146439675075679553713589377978657349063503541334765646673125026187653658792553068281503951581866974970213240403542883866282476939198450575662141986565832576669776596517157488111251829226593876221546559728193953263462240556314189564146191726804144073040574606227944287592614864534437351314461501881062120313723629967065954457598500650869804018595882718872081118033707639664159972550685431429494941652665415291883472927099896189547302621132500508852402552073777117238622242956884872057104828999396527602778967954976886930009790988471172973982848877148915733691071690502183579173383802701523577876410098827415580248304586997264620977534183973915038728966341493858336859906149405596080353007142019450982766381239476509334049401547833207494230786162455733925475328068398664912597828264131440149845036556956612772426672876745913573804892647140767365992353505220531988831959168578238243204828166530138315690576264418127627095191839355963390811495758791835282576500111979623987356680449021899939272997)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302385008911905258670913737898378974204139275767600426536,28383378280168396402869587400428941386910532831007824665980519464808787499,769331915280779126331242646882536802159943489701588692,3464769509001589231764846032499229162099582401825948737062726918254300,51628941767727679273677093589858821502709522428018933074538220,3763488851832612072969928617712,422944290152037570748222387306217793330111284436074896810644385658,57423921817985237332324987508242369131181149716759653249907281694652006508629754350823592000110000542565955874719,855683115325745996695119282134712087126912437088144692543587067724300912812398514066991605437666086399999]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13446422341566126497688795940842662003022473688739959887686656956148402437518732669081678687115110228457460127999702504343914256243639477981017823921906321520487812358926790705267155217545503427413598669617437007389656673404155734298004474163809588201303127915974938609689871298520121935200557205954023477860670296649073057878213609304910723354167550783887535049640496281848343450059001718885979482777449039730515778554157135285169668257446757437384921764065505764835416922643617098946729799532323096704916526713972611388159755201083297123052186389325248050121212447908177600398788681800771053974908596091447530779079372881146980144160759164919056653511071246392582300808729833550176239741724373913734114658540553900802560593587223994235802383804357880756934665832165255577987377421954985839094938877520580666797398911349070562560556766166598547593482000706337259799477506402426424718048266518980336815792975049126020301146019979506876467163537653178761246126496425581271205817976820897097902938935733362741424964218971106389506624460651725499694505053830721089882170560572340168736691523120777710078132675586950170481111515525096843234702049705447691834515803803953756620559283922339529083418928793077059040885713930424702549127737848487932558089360619363919368482033241474111954744133094386086569027842885377688834063380716969312699870607368914625492814401332155245701287994962343932147355249874895252871864221271773965869351710317676103554009807880463785908728638875444574441396574572138921966393370658884624534265769482621528471967346732414264355402375378267827566926206023388675836749255222827499209842021468793532039747139335138531816233493514974128892880328898280864458079459011936729860324158788269316643755804521245937872314371796689947945353031839979227463771787830359348593342592804802809990297775333121584657226135278177258792924345497161427559798306728012068017132683071933907037668473358937250823351133248856645272964128542836254781419366061554675281670791000583716815598182798787230502859396864182911008803935742275370892578363827774441975745434973049800375429333642909618172153258570754919103187371013959551598908944843258786290340886476941734870419180057164872423967029002709945245581743931893844453556360697488034438835867405572508372258553308764914360198977700011193318979352248468016784829849375604343947271054543736899601726819020062483468364169636562930747496457202890712917673051730440564291576865938791810545319894943590834798471528130169301696091122797583826739365654022496964852982394684210738091409764523772053520048042118584658143894235434504850429251693044170202036870640079695029213899720601134491629975254485199655107939218805619616893071527227883451964980578146362466070103164235562885676252069860883416610584900121359149963381833982)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302382017948804460978091634037524301083504028333055979574,28382569432400834560744886469319099192928138586132185909085449794853056627,168832402510629723235162177112888488052,769331182076780479743724549382417059132516048324309129,8999583127050482617663046924620211549059527477142264885386,6302322142054135332880434634072097699586638820915866284172,24339961197672090489566136931365005,6302381995660458465884826876566538085082596245500846682254,422933242207778015147818319883329435416277513664191116937748000911,3723869935314923277035865157828,253907698650631608804507435111357591750,20527878483044863646729603318100225,51628647429807879488597882335677573995418256071335389378687270,28382569432400834560750885933986433711857252950194240628295481318295515490,769331549905326230816244918197340960264537797196820947,6302376029445845497603384294458766766984579988204496925173,6302361043572985690060591508540776273156215790220761936378,6302361061476826773161147511420552503172034181971358036476,127827432791670728024019595477721509220035273943046519194140842857659028100128187673260543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1178918578167789156783785734531348958648576900863741476078425629783853902836501669137893691504609077109559870527440927076978333485463015369868421147377901390101169855072321836936716307553469363524633766992797446646078440547706208207967629375271782570080646145676506274417770321418405611786336192343345858771802955502793750976236932471691138489686741352819017395900733572223641315906027910379330529837979788545376219028702061690884345607262211226208489844160890934513693971777121655691908167774437118661621624117642194841102410283433579679084922180434618927223789146013760514353607740007186451686282679672252644203237175533698549389441194715436521094105539488543445086048202455405773183991240183564036784870235937402452498467708908263453262382596602310072398914368512548861852580238605127091438143501100338343165058649389404411936231183951277288894668580136894121202765017723237847038097611033088503316209022233794978047730356327233167621385293119389184587882610220729097352022433909677444183590999583080038721666872248456534516502746257960207750216527242882705027634944229713449535550365186388544885874771955306077989239230607828468788605026843813593387024969292617589602986410807788823213064000212897701400615862156426316841567421747737636071484446094292430071126618845967944139930923911315881478027075247539267796756244083077161131805836658551581231554667274962026768151731364521861919776021671224889114071499673416489151454518970925041581256092133315097494606364378776580030119881452370436739175930669205744379218183589828225816288444253087744445521432389340524110203487709508231540877577565234703316707559738320468303842905588154494069280519597826711202536747465958527458726234680566198544153604615492756182500825523209520997890149951269379415182493204888555114058503379904382761199550417093713912578663038900458974736511672783000673189972773811091626368822910541597271868584432746379928821374219553375848909786178873850147976172531058226206270520113646555662202865986207112256315194173345405904458860579964698412674323717493771180040363862563626804122296349537009717802328396516895768052990197094055793869576510334670354430230458580223545050271777882774353223036522243265841158721638736146299804249455546016759909520151768078617641618929132761514385056784966802787129267909894882528977791670655132075803782711179973158809757605763896204668601110393679711783545878871527190707552977267789057821363509136171756008813463995829416625330368122753124457117302253919610081526199370681204276031495394916967649781259418066441708907996411874240023930556251022068492486813768124846415347560732222181622986537569945897867750347040536248714679055277536048991618488321528983327003406590285783482818384949324300796166102208324161676626800257265636619949399617846931266699728221997891629295508985742748160184447964796384578222105340472852973144654173793206963144233398879238763826512545032)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93912497812106992156216375657032467707112105226936,301056327482821820817912505,769326433356217692002006180917004112259890445773222586,686227027995985861230861873057703557873738557769034546529994322620,249920014593915945603416079047754298047,1904721992009544800023528496431418962189944575037850188792994816760864258598613696,6302310167606157525455668758633089954094382460530953859777,769333376202711416947650084211164537222202820597691077,6302379018949095109120614109888931981497140732876513653447,23071920462976258778430862808990342545291948896194099957826543558875614345996817969870,28382569432400834560744889027080507649695088233954347799422095235982078671,6302322143150886096085692267905791131755180944111082713808,84416120086082913803342902408424960722,170820564835397180180180210677082501846,3464669120166117500091660880613578333966949785544319575326786137141975,28383162636804195301595446967389888696994342231836312542399488044280623833,3464669120166117500090928524059549608900036758113450343484798488523492,2971186667128732985179490136807,13381035170253353761456693683714755907792581353,6302367043769518983927473989815859978144636271861639197419,340167644704048724891300513352047988537522086165891109750309074084918570824433,2466271571725911845522662109939,46493628061101403789660607149178657024715084392758531341255175341943862006,3464669120166117500090928747056139811046473484867950578633319082406647,170826487982404798873636905761965585144,307104350061043831988171514,24990424594479709274099613114348285,304684727138066730312479487,304676167326363787934249728,37193104151229019239170,28383230039961872292816391073200244936942612605430985500812952958477316881,6302343101084856064850496336130483146125649668678337475347,1372180688714170278745498026983958179656468,422942081593164552978370502303750112773180640890126963960190382872,23071475821353587484240436296407909183725792355786537510265678289175722837810851951391,422945495870519201929778903733892726810176944768253300925237867300,3050424504739119251528302048038,1047131988947579934201333110105215634839317889542225532820594943631307327722212834830682174279,232510008790227636721622130911306447567659325302843804119203954800481503327051,696978713618045688164392671673345446294348,3464757987054871073507597806485511171340514146810397164888584216687437,380875801076542699844899687769164652708981201962672686259141143180372137915227,2786699488504073651168884711676631996940146177287599569921325359061219937983542109,2379065191300214146418563938149394224730937210937468067124260387890988099560158059,170825270374239524798676016297181229932,11329998273769535584764367175291858516746711919,6302381995660458465884826714000246089171332136643096523633,3464754696045928097537046863067189021739921980979393251045308399661939,1399409258376337055235349028724772428886900,43292821979977082602850201314856324792397997806653273357667892034823566198,28382569432400834560744889027258913609953942944214220020149356491365594014,33751197367694818747144025395966879,3464669120166117500090928836335348504655127955861382950599785154655137,307093723763539117212087236,2228549599512456179750711505863,6302382016121927414314462986282920681876712250353076450251,3464669120166117500090928702443754395987361783341324229063638492787663,6302381995660458465884826714000178380618210189260792542161,232516856185427268846476694096642014585688148561497847531340060068412451140580,15603942063168600678926918735978296361133692930128257770395424745216674415613271913471]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 86320075112443621923907334171712234026943983877850736072277611718482824482561100198123010697274017577833328921318345268935789319252239668324352633584539189739800515991291836409304288650197226822609977220297516824485401429116064893483130948202732247353596332908900573924319739912068570870907799275848433989250181889132300872376561990154317798383691168511161434624438404211812260357548969889532938051706963706674763714414840193762763172974672031573436477527972632965789335080041378180625699347915595752613082576084219205932733940923999274175517273316236625484583447194434755773172358364750121114125572235495235318212313289956447853716548702029186111240062512327729944371507641129069880150418815074867758481670416747815524392263345997644773743002924365739260745881396939819677340838302167021962657970979290286940909762194189423356164430898860528603207407984135738498517740300921782838457867783454927888575569280078457678397136710644914356105184689894918793325019939871368971421894753775336834865657698571190106356370409964399338264991057015831700414590378458162472294051026631737649375476161101436747657084741028377002092810388135425491172352575534449962254394014778403339576025748463664758110832623525632602589475544468735311431649695947187185817563552847446181505444532278388785599309799942990871522562589175505775053021836586296540871680027353555345957008359021893039095333682455628714806392503548243644186977963033255411241884153518072819160918017433137229587154640030329321787816388175656222060301323562107128535176023997064696942768077830696170956890842194696181470276888945033647283691474937136492695349163204578685280551578110306221143613694528996495606427977324630253355427111164772435073336480374588733696809207718786563291456233208427054671121245027846649836660805486297572454519311296096839496609542531077061438033481187845151483966861115086996419544048586189131212082626827309702484175986327611050495178505081959398308459902633307492694187273681573591371694565650960477179549637859384950992506766795187621091700764106525576863309156642810287384290207676626328697628320211058159860754301043775724324830841944056869742862409507802882809203261195822698013349739606514055062623375686436433060827431980032278430230934584358327049304355425925099614888495388695573640640595669208779622584220573190368787623854330174605061348889842807710901090836338078955992642405801445834803125263793082339164846893680636217817114399379249401597584980845566898365248762005832459325029604330670700000015178481323576195202212690990717426615734997168559210687395128539408200956429828421762781354098944627179634891138573441277859982617365349797532445711810201991991946062177415425359265320679084397594056090182156103240270951256381794781643207865942764658648718236171872342416677020533864158030324278189721146521182067200706502056870688548156759655311230851523528560905571308570324287759810548121449925264489943969542376016681413679669669174139470977423271532946067616878088254247568979658951479432672661473832)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [5621571813343116175203220464105059711502030056640301940400940542374943,51629113308450475752528500441252324766593744198899853987623971,3050356800613450082211859149860,217629966953473944232965158,84416120086082913803378940003683939369,224883521871146326923392043,769326433490071163854026534904957147839250789431555116,10385851615280202795499763614626865,3070196483124643542324197962802,1399410589551444162101782293230768832689203,696973397761173752458366480077894745863220,168830130345964014029154641981404394552,51627593042941652239723931290344407264488358654852536078742755,528258590493150081183984831532199938191025957264141341750052828428,380881433777776403074800921447955709418647916641191942670283593872559784113422,380893470423405205818046207662179520551036991375239407824435797314806090085647,769311085983241382833263234439307352712430713238926739,5284768308102671216168237465192422460009659840528404354880904801072533,769318759312863167068919847771905226238268798827541910,310731423892980938812470679,310731423965038532850398616,6302337113678067789400252305022883897670129455627825886617,11463938871868195312385770926908943873388885403,11463851758253035556354208430105634280446408092,1399410589875962715760209020013924853265821,1399410587604332840151221932531832709232030,11463960652598134244017264328691433627115107743,1399409260323448377185909389423708552344992,1399406599920345485403603221110651868198305,422944090412845438968239584452256132811120881680083054340689147298,1399409258376337055235349028724772428887459,275661652219459536560633252,37487819466748268164517,37486108081297681331622,92085665312487252147415867663364889481602956834215,6302328134577472852982439672292375964883094244916882355624,1399410589551444162101782293230768832689577,1399410589551444162101782293230768832689578,51628696580423262351142960824482311812628495593713494218028459,37486108090093774353836,168832401936223118448099182322361218477,991021897111188618511457395881948262741422,769333375979731201510132966558675309994166192077845935,6302331125539949017473505960019806193493409657092394235312,28383162633512583192840631400959455306068861106063863080503752252020012465,6302367048885310003257772375846708204632594892400270554546,285340734711847585269069235,4327494373319885465059203739928117439167447124358354461307967250412980,28382569432400834560744889027259087837849201012343588443900649010052773301,769334106507357280763943110135155173217997565803673081,824296339062557590333747423741453977867272216267215358530845266889332385367301332487663876899470815671807]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1437281680129930227679044049290636791436786477222376360305317594418013692388770801097296107823963937572946176326751379394729048655740314947719703638145429003899143497368835991610245545469863600679287255943472276915260502789671460427342874683810000244000947019224193072069934809505671302613018978166195203303870670462203719834912314086191031767994907251375533414185013783084365613755278702698603232955892394094176804724625017137475325479172637078829138730573612578206230684112921320581498436843431009103101069675618266465455181251703448856956336327463741485669091000096223217301282813605314405073965749873333034369343541770204211526567307000391627342320629586435187443403745334902913675249345248775158214823818975573394159652086130373508828206332643246761330044549445730461289553657045155118335473072839400929323991401692109543336580003675939946062221719530386842298540337226650162635596274575633414992220567759260405242752329747326153996889070674544408341790210863365909470337554381636127864097793559593570202401358921299988276933402863024840927760210953737851526291967283031811307989867239764099361266853870438585379223934421110875783325489335749690953523302959029300323954309787108718770188048088186802441640480109896570929727205393145921644982287772363883039247197888600847264083762244673216122046063965689961014873131492309770170159848868870455683069634409485176939087033783550400519369227373356666827516200076281445001765533423965391583585032906992993451479947247266003296945608785552224331555428616186449402961885170926803636318556270441992980384834786922966233736688469793542808616637786469251771088462682200013065698556861937259321699999352948731046259158399674338805214453825971326665220390968358724930046731452089943922698925755290308196181884155879352534178929493063305865277439470827141329174822876674754868981348236805896212899995487206101699762121233894557323274205267405154033731534607012468537459037182940424350652108225080016437384282145591654327675131342508679575321182116324317501953149952543930691719940170709957295313108863865617262873837256580671840796920495815553150139301442798503744468476951786124831689933076765456469302967355314133658371195926930576909308419875081775515885135637256393714500673099807778486579543585828392039215253851419633705919017618268860386715769083815460456788239918449382420820862838497671241393648216404281240986372135879481084052715365603381250334406390366381547372420857600628588218673134383269576390712434974494859758829442370251819994729603314241301558297995112008079461163618264472904295687026948973750606614503262902798160418956924386343197046957049118302676174731913876510719139226524986495912262608954963543672197705269864401895334499801815111471250123672465357668478254138432659673271434621245983654132190341544524472070866056579818413110136597777314651544987752613424422683128955866252823065446221769204048969432731569812776392001444022342010596362720433007483384159217823929059377156777645418531143149650057580005660241253077350650319931407535328726423017374408)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912854624030168646186640228524830080896200914500,232510008790227636721622127918152209656139027417931524243917602025995930416924,70271838236332644933446212304747779964489131006564469909647479524191636646573874979637042945099708193,696981373372111472629845386413493019752242,12750672006955243355632408071412354153501712648208240292116758397130930953567877925072557295417210,40888145144162120878427677158910893975825387087735814607943403479664223433382560377479714342738072067281168512894,11463628503108892402741786108900139779908482957,26043881732821378235887833511901075,355551030833581096133729976828553966004994202881096246597851999291153867945877,108164234615961867897429064396593288614199022598041,84416120086082913803270827221932488602,3486193909219849949115162048412,769333008953827143372372294084930556527394736636376989,28383405307592200082449450143770565311776440974986156005734512344072763319,6302382017948804460978091634037524302854391459409172936635,769333739704645808823831385986356836079709953727969274,28382569432400834560744889027258913609953942944214220020149356491097159675,35450833906236501729764997037491116296217532524736449658607776571556411389,6302382017583429051645365904486603094675320704495189800959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 54048727103400191443003180470088576927950190802620562904689456501453579721016441933469016691177228538999400998525057138945392874452219222445092169897326949489914043241340340950359512709671199396414348077852125445443058399475596798292840749331084220267512808811069685496838375721443947127718959181824269374301776687709309848853303777697094796964678730083582440327005747695155753992626799552217449845966362513419919425493078629097842778530750525239902247072579842269035698484577356383285140999935555139585728675145438038708481858706164545540300140689369416484065257229735794381712291436280643289465524205114692046181217231509111992575921057627567679123653356795377965754855796441824760597030610186832705552750625654745965083549534560111362542064910580729566372710580271982647706825987089300066936596548330383194187021973956323373208274541039657978026714146247334514704598411741087796895364759879906549621849073202537698826066755985284283300847705060625617708087381095772377457419125627773178554306788182648076554097787830859948176971508373356033090236431832741964778252921220972482121246756496699071532696355426713018169460637235390347584524623900077652404759514798233981715124056395657307841619155012622064035592691303710064237548708351646570510848363532686157909015050783194667277227118915670222752927420968959012036129829485627275974754034457116357519833761333026436220098196233562139967181342212135792222091794316282432893936926286399370334486165182142590322841682215428466687996949267978186765110688759972667081947098107308472021356282189217188509688297663765918456490180658257352328180504686329207972128339850624789646270559641841006615555622917189462640010411736998515941738372285777911822935717163867661319551705863950999482548741092498522746060553662457889112378829540718677243007252854765684221604870227494003342676308619635927701624396662113341343872126397142250215492758788784902561706568526874713259941810670799404408025846931739013047577512385824986693281719587191074074536545384358952865704687595436226168267274351085840225461456310426601022937726394914461135953730062029993434697591516980224381003804749701662918499098826474607171469562382601729540229961919288346354345607931520604296257137084617760285992403613865898264364399630039272595469417433126428275608277239965953100450244316529471588766921097223509529107887045788926450033170115887025899074012203635293137799356862799105661081903097431859526582802814474084579790647791404862631933098882022030141599709749648895292482258107500634939626774093024983969615600602075835650064091131985918937779385664316822744497212540970230768624582574652242037997687858630287955531071260639165520835323601448311411877558740443171711199528939149992775199500377916219645297270047033380040763544511217717811443366892327823378865565718694890088727841036339256504040333282535748949352599309335104632506864149728856104856437201998681644127487700)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [10385831793727151515569405547264003,93912810022539771584940354734661853024634870741068,3723878399419406489255348451408,15603482558542191001792745241555562793728392465649030691653814363736377904848766646550,11463574053941851433839386236988189885160798582,769311085983241382833181193596024326247074554461501844,422940876316059600883438984539725734113698249182923761718014556565,769311085983241382833181748201624849592644272800446875,28382569432400834560744889027259147727545454529435852189855744999939783073,1557319537208232106520525846639697545607588,301056327464807408079780262,206055327889384462457910144956625959336,28383378341052065023754210960162937244507869422130373617261778237614504368,93912765421054026983998037376193258676371947043249,51628966296635799187659894852692000421643224557010578031557050,4044414933314803747215200081405481079675528312718598211290792103950786,34236814134801179791982782945035908722696255125721407400597606639829367241,381753234747063672133646706387325120100910640613688799882496897065176844659285709878719031286781096538048333905639913,55318765303846837152034607427396350523532733002398282934953450916811726240133806672097885813949833676506226735615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 72224982867954821811965254280199401443728499312511599512089548116801658672373907698323002744198038564221083260743140458037483609058541098443321672698809443373930517100418262416783022065932219454891511055326416011171622609465335038680387559416566118777802881348948448694073829171708686816522695417261001223507512276025567123885852012419318820148237984425143111017746229361987177266730571653772578793822662588255004352622989102793735966424153660545480186012293741607413620457573315218232093287005805369564108781696183575251289262567571172750728719048351131245226976703374893571638192505276395972601893981961222098227168901966930511568919315249728488581959434669816815337199104502019201144506585337963075576244364269463061801492800270581408082026022064091441397730804192340628512471614900533799045423644734793727123916416100520854339389842001647753674694921407585443778460428960325686799776865559613720566936650711340430183315771310997072045708015797294410293132182053624018212544988514698557159307578209959500583092085032895322043187603611555501749296438348596506842840535284910397419034969792188138991026516609143789053133147805897985837429730238010539556257587161478510049672429452943565356482956276138814321034976995492403496426075722440350102842054431418088317543493730569949533552344478788025259726930493620589133229717370352508678115641932647478547147655233307846947162390391823926626245054942407227684475588407118983586193912013204044544085517242055110503727424876192406449346559849538154253474168066580785678257503976905802714237912630849010720150464416892679072395716092686297116076026833508615477994520019185939220407090716514884960039951862774692189499145527075579340953644759850514665225539630801590931211456267133545123394589578120919066095966024406560656003895876848108375798796167357373810687163526349263394909426075828209552160841302351432527100676056871999485151874835516409816789374071736724571336731689420946447264704113942930357982620008358386938716150028350204395808799654845738000266222915900077995906273102735327158373165525488065767231306661913861880760732505223913662552350072403216329636800336403510227016084797370438413200710349732316168638040664471403545157828837749103384945819881161989443866422481196798866354380128902949540017999267195883900496497532720878967073381913357648549711741216353011153116271933865471777933989119173241994581900421997021747723813107786991093357933557650347251422835810044789285052024900721586874419030594753587086433316885000464246888854930825075517055890194240788424724234032872599382032246122645995208311800581578637009698595738824012355527278106501304649689636319493092102514496325195220875424616669151097835018288300935105392165391572920469469880943389855206460704860036833899295251486170749998674468876329871123594511997977209914166379031354631261201017815113780939207329131831402866307363339155041877810924)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93910044675688645365378563671389688262582343089052,769331547452189812469454080424041976784472724288617443,5709682301696273456530777796160423772669623272,769331547452189812469454080451847270635609195306859497,769331547452189812469454080451847270635609195306859498,769334107577793050293413020926438221736139624828681204,422933242207778015147818456022200125061753493885786252897988951032,209396639293560405321945624968960305262492550397708956785709384975788093280819789335673855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 296856075872264073028492615044557323701785128981210991130181840410155949413445738472776983805374324290474918220717948207740532993218003036070973013446841237459944103475392156140638314529681394320329208367803893241128575351165974605874218388168190644560894953195979101190770685665110753444772143969216855885012762763672013096774505306671162612596350999963888944471451789218165621909100491025437309123021959114475987350779178192807153728646000822297097099142395110348772668909151247533764065474419060625527700674329513100810727981964332092957514466023436256818890709552685517749371647799838461262603186278033511789619216121392475016664396328675888078637206041809625289739793860125365011142241905797080181426418105673119435382285167044899151889728279982254958082190543930125659724136298500418405971963630014861586505565348896207359598773802516375563877963500079945625867479133221884718622196512007463070064122140615145971043700505095335795045558424549700674629035053105040952645674173221648938977732865079793612077380207980378446667717395374348633657583537967692691864984995358370114894278364739409244550964109182916366853300052312976460652570308220417242523393379274458089657954225060676686027130853089806798054618063927749235870271857652776413848993601668345365204536537315010883988926834144574374041397557707317497503187715691229070477243215009027711151860384604417359135054855889671930019088289009299466544997075381614988269206876081018234942620670624242525399240261208885920149475732799583074131432275713641735623836350569297319562850342653268128015775026986656876074166464795702077447054902381568371337927518403537924269943584156728657934115161249066688381912728882601241506407473774375890092921540510336111958298234686068771120456696196130731434959715925280221112690902361858783543558929612836696895799694463690853734661539377166135198581998830723936400997364736146805818116431144183407123339020193603377310829664388294724495041468690515812730398559860098171758633652233923247364356917050493315621263942657517021909489669125827284614081119807577455662871914075007807606187215095177792204595956206607009730089447837724611291146930832401263414262626118969753979276727859366832196791711163191520308380442670625920869299056595876884693393169720868644738726744276774593990003861178167230518294464281663190821958093222985733638814451584096671284404530259860274726115461356225630196104421414026017265746390553594463599306887332285209126565567628969696786384594372336170941853009479548030622341268470322912402821815812573453944226967380158765013612451918366731868755986172216906185946675034665679802764621935314117259962805216079475871543244859176465009665730156920440381846010539814104436600627158234677929386474043122683032062312466477478961282585852672911317317294996146188120035211811579137899374692762922303771788552)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3763492480381246622294750411895,1399362067131573700040759012646300240886969,3464734949789980626759298934740351711974202515670241686504231664925883,11463628500450274092453437948167682155296898275,332930639612011958133493736684340491113540301455685070409149671553137076649190,11463574053941851433839386236988203079300332776,430395450176852902573915371,232516745420400811983506138016409207547740720281766955022340898687688993946863,422945496434588316120844455834916194816241892474795823383448960243,769333375801140105709545254573387825190024922531151092,93912542413597389217462656305157137528758740499749,769333374329263700017170452157375775658398059997740428,51628402230521340946380544999179674243860231444891487975030165,6302295194155437127243718871970175071660117757705617030580,6302376021043103167205142161985565192685615028225915010496,422944692965572178781884469220573655838672857390788290230353182165,28383378339412988463815315921369563763771265441933882648064560883957710299,232516856266315340589859366926619560728028437520112977555309838575540863122943]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 729372573290477628910952174388971648476760881106544784117386954811321638268059808253132392952581067864776640885209406819002774652276291535341446525744433486195322965278288103497519408328519680640808384703627152823751980978941769532395255519758206239336455370894063800311688291692715382029158119491373188786152734170306231772154835981050479679362325267443774728101165387552905434944966563828550643845994373218994564927508689167545038862004927580974288173094491234754175848316289381906764454969610894672659739916740594443670962241615037411467944386075115792398697770740223479473914261984362777529672854269444738612063233197803879066560512583270598927645933298846075738893941511271923390581986077598257700829769320183510090343726690736400495986410539152036650626010358485312852991090147072216884073018599333959519541330598115853876650236822715034016395545465093583100571681841082742426623746281515224624219938932585780024658679142792885343394872807788825068056118470499344965792361884337157242654218484004239389137244526623610196245763250393728803539795589604482197412317430908397028216654367673848790325141289397870547073979143045930383926583028744528384383474380842532768328722508893500761257576707026634363474103493395248344254892383744578928980709130932140905172204888457883744043929536843207786273055208503293572219410588760177147599211096491570460699319722079328193518288097555228515904857988025074302460047909776628308045193940929652817026424100234599648208709396591952168531772564390389754935734900612156595207538571459844422906870351463070543523568302303584421817195381457023113869238299216269616244750265005144805308015044114238203708279019002218448935761036326743281177141188981989954512036556822627243819222626811564346416762302925750135038151372463471867355293307676482356090364004462507117083391140770318852821401438981703439246376632159426291333606655938814688334000809430276737715154464965559333167998906246954718126150992133208742016087036236588594393374627061204860295885451201570720846021517757233350115613189369540251194225272847696492385705847094297026249761757548412971994754868872135031747497168704113794504514384173851725123590342708065631231741398138006266195311891450141504142788175943962374547040289946411237231221098190738997074656656506854112317123741000790228829305695328141382868929005367192965651255177984291693728505884961114038726721149495350078768316771680924334660892887125433097232815079923419512734401701994784036796926482014672030663186789354962073308930713768351737471436370292646240215228290953688262829869562013890915544213373546626819275807339920142321899150401842332276218641022417554829662560765082399993843142263118474899308718630763809172087268953434267459371107877870761347487064368825024580455511474180335721339682679827719685151747683230692280747255693943912399574311115644270489527602446377560)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [84765979071704580283025622166388405557319743669009289033818613784852764541093466881710265437805690596,93910044675688645365378668848969066429050545815270,3169277632975053047279622995692,769331912827599145195183631380315940725935383812292337,769331914299502774806627050888555108907005266598608628,93910044675688645365378563672127612073124300111607,769311085983241382833181193596024326102950565997428473,769311085983241382833181193596024326102950565460426490,769311085983241382833181807659019379999926782732320507,769311085983241382833181807661437821934966399787384573,93910044675688645365378602358048987624445936975614,769311085983241382833181490710096678053376717186907903,6302196416374713408169425368491246819228563549096311570177,42187652886250576425747416365394129076180868476520352879405845810554650371,526613085935828875141829862351631804705950724255179546537308765957,628634368489743649755437951670192566676430982773869005353702965002,93910044675688645365378670064830987944772454629239,42187652886250576425747416365394129076180057180141042811033288006371164041,11463628500450274092453446212435138961858674642,93912765421049374523694071663225307727911858782165,1047161832409553601306798906256305282678756638550614387697565329710160588849598830432434307071]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 181146978125054273900388426296802426956547257581666317180573834907026050458964423484139438519017620566210513905580484701721988596486276591147319048005615075439281984588246727203962573388799047619289570069793587739481916507537765480449430382294912260983846796567490912900492984127331184673893931379498348912862171339970750598335281299863876110964426246280555588860841876502139019568507674060082956549063529557976920574532717409271342854798745540146606897637952120890542257077899113406359980254990699649727610284382053390143380276106149216425985682356613521550567567216947076466118787043775619937138906640150911291354057341778253887083132207805529057051212321707976923005373670289002391753039612116897890880899757138730940689341076450352574656513826247076088214233877032329648075326923405933106396113312093787937057970552966570238007135754479699398946220031836603706669403947845516047343524016304742049269274704542077280607275471629083251851969896600316440372581584484107007661612186736267702778020600361423308441623891918109715375964072967000086492403060730425930491883406327069129212306726690851550858904203474837854165739374360941524070180451897603356915568721315616600206039141151580705967118433075151525141945656839072300668906316228307724965184714784325379764523296084640594166191073277938850446707428385888518926484123888269876906947352144469347403892415452998695389623083190620960401596791733006135477082516758031245069385128762395521950022914693874086293537398570919637252032791848207712621597761287454169267766681128694278797472315297741669662892378100546630026434020823992187724194415115856730211698976042649789029416796446959081818150799402241834492351592025447407402220629255881559799836810393470404383178624279050359347118328010367767296558849161414078939151843066137209650470966508451813538459039700221576415392032106889528284900358980029103283423835022526397150946067268548590692471793853363140707745044937790370943246938223056480309976001748701039957462877451514957733296305938394727174792328663459743099704861984874221676113338468836783476923642613705087902370790093886183198160630835496634873682038036716656429447292854901226320926984117574147145776938933835629426130336291803687305032088564421891920554121001050206843345891750277159759475144257669443568883983566215094812270460925532424526363135362715967224073723834227219980223391043460818429227480868685351896765518864592611688844266749539116294140272571852915883403937096961464995405744236185795864762086780528187766594335967694875625191626983962431535563777672216883482925637850243707785640682651864670890378915091716789794373338685715673297640980758321829499303494109584559110062762606169905768419910707583349313040723246173581052166298141276380378360811370628580175517258032647168378176628038630174930081610330342557669126468564001014536990943149565762717354046223711697926123684793684868831535263496431306316264968979357883471610576757169471613511518755596799101890282207446540681556112768167290419611443448544)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399368713433871349176445062032185615499434]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 171 s24 16384 (Replay.Compact.unpack 171 16384 84335293777301681849960402992723299050375901541942083497224528540574909948323932767696369836186846904160379126436972613942724891654585684336397150118323755801000811502966798470960869263069091393789823796411499506747495197583150514071540282090635600546386920634566132914091312704960524503591318322585342478692352567355565619585897754573941311406618148642467585395512626322379686464472969266021234169768836393993894670456325061668225428641867546604500145014197802916961669400199247349002067557002730732884325278462760296099816380153984360338080369046625990715323543082035142899530067353151186474352246681372821013844961679039071220758992697440322464068115122756736312589544509777034034118104000932645137406880505193710774460656691637938081127299244752116455218073028138967824395119886309310127604173916108946647618476873875468843794804591077854624487120986048194869905561600551124506333160749912402164434451358538331589924)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426758175892339648847325203572305868643328332063953649664 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16554
  rw [show get s25 16554 = 231584178474632390853426758175892339648847325203572305868643328332063953649664 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426758175892339648847325203572305868643328332063953649664 : Nat).testBit i → i=41 ∨ i=45 ∨ i=58 ∨ i=65 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426758175892339648847325203572305868643328332063953649664 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426758175892339648847325203572305868643328332063953649664 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426758175892339648847325203572305868643328332063953649664 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=58 ∨ i.val=65 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
