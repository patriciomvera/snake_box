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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311090339971) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 7379454313395251101828) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 81605370723245044522893318))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 15944596496389))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108525703317) (leaf 1237015))) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 31338296188951))) (.fork (.fork (leaf 48930482233367) (leaf 48932092846103)) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 1286173)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165847))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 35736342732825))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (leaf 88521357631641) (.fork (leaf 88521223381137) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 1351717))) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30239724199971) (.fork (leaf 56628540137507) (leaf 56628540203047))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 1384489) (leaf 57727112241189)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (leaf 59926672416811) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 61026049810471))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 62126769446959) (.fork (leaf 35737416605737) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (leaf 94902964506261946789871642))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797)))) (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064504365))) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))))) (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 1564735) (leaf 35738356244535))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527))) (.fork (leaf 69823216705591) (.fork (leaf 34638307647519) (leaf 69823216672815))))) (.fork (.fork (.fork (leaf 69823216672799) (.fork (leaf 35738222010417) (leaf 35738222010401))) (.fork (leaf 70922862567481) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))) (.fork (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 110514274869385) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 133605092925651) (leaf 133605361361107))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133264076869) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855))))) (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 9224371956933029675162))) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605853) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862815) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 63228831637603) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231)))) (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 136904835916005)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 136905372803273) (.fork (leaf 136904835670185) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 9224444023324234498218))) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 139104127639781))) (.fork (leaf 139104127590605) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773485287) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202545) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 114) (leaf 242))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16846348531) (leaf 16577880275)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (leaf 140204713140467) (.fork (leaf 139105067229403) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224719037) (leaf 9335178535360133824700))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 115457101795695841518534718) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345))))) (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (leaf 70926620958785))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (leaf 141304359002337) (.fork (leaf 141304358969585) (leaf 141304358969569)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770504547611443392))))) (.fork (.fork (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3490053))) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3326223))))) (.fork (.fork (.fork (leaf 3457297) (.fork (leaf 3178773) (leaf 3277077))) (.fork (leaf 3211543) (.fork (leaf 3227927) (leaf 3277079)))) (.fork (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (leaf 3359007))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3309863) (leaf 3326247))) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3359023))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3359031))) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3424585))))) (.fork (.fork (.fork (leaf 3457353) (.fork (leaf 3162443) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667)))) (.fork (.fork (leaf 3490133) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3342687))) (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (leaf 3457381) (.fork (leaf 3211631) (leaf 3244399))))) (.fork (.fork (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935))) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 10200743943))) (.fork (.fork (leaf 10603446279) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 1695751))) (.fork (leaf 1105999) (.fork (leaf 15033171975) (leaf 16107044871)))) (.fork (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (leaf 16912449543) (.fork (leaf 17046683655) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 647179) (leaf 1695755)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 17046683659) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201194520) (leaf 116558433779736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886)))) (.fork (.fork (leaf 98966650126366) (.fork (leaf 100066161770526) (leaf 10603847710))) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (leaf 139648580960286) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 100067638165556))) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12214460470))))) (.fork (.fork (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 16107044943) (leaf 16107823216))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 35 3 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 26 0 (by decide))⟩⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464439813,43759407110,39464570887,43759538184,28589718409226,46181904453643,81366276542476,46182978195469,81369497767950,433244361363471,50583172648978,59379265671187,59379802542100,85771840229397,94567933251606,94568470122519,19596021784,27651706905,23354118170,27649085467,55572729885,57720213534,62015180831,57720410144,62015377441,160547220000803,230921334984740,459649822396453,442056560644134,24430153767,398961164933269543421546537,55033827370,63089512491,63086891052,34536232497912903700526,204530908565551,239715280654384,204529834561585,239718501879858,204529832726579,21745864757,25503961143,29798928441,21206896699,208931102888000,195736424386625,208930563919938,208932176760899,204533591281732,208931637792837,244119770468422,230925091967047,244119231500360,244120844341321,239722258862154,244120305373259,31947657292,33021399117,31410196558,31408623695,33021464656,31945494609,33020809298,33020285011,33019236436,26577834069,22281818199,66311589976,67385331801,65774129242,65773604955,67385397340,66310475869,60941766750,274910391472223,266113223659616,266113222611041,274909317206114,274909316681827,274909315633252,257312835670117,257312834621542,257308539654247,556419732115560,547622564827241,547622564302954,556418657849451,556418657325164,538822176313453,279308438048878,266113761120367,266113760596080,266113759547505,279307900653682,279307900129395,279307899080820,261711418069109,261707123101814,560817778692215,547623101763704,547623101239417,560817241297018,560817240772731,279309511921788,274910928015485,274910927491198,274910926442623,279308974526592,279308974002305,279308972953730,270508584964227,270504289996932,560818852565125,556420268134534,379611858025047785011482760,25962752060549764190518612958613642,35421892403824187412621,374793864665728548109258897,196734912055399041382967610202922291347,25962752021863400147132925538177172,3169281252668854065077653868696,311907879299243541086212250,23909610725211147210907,2416152733,4026765471,6174249120,10469216417,36780085411,3490025637,4026896551,7248122025,11543089323,120960507809964,129756600832173,116561923903662,116561923379375,129757137703088,120959970414769,120959969890482,129756063436979,129756062912692,391704363136410020340699317,391706724463775439332184246,394124871286943072905269431,33945864629959086248120,472847183614137,481643276636346,226526510551227,508035851194556,516831944216765,25962752079892577304348280902127808,25962752060549764262585005237047490,101210296516,110874169546,379619974628471217820340429,111947714766,86177910992,111947911377,110876397778,696975387951878086046353748768247048573140,139587144321126226558567657786004550357399794487510,114094936279,29856974723800339790458176694391000,25070326037989090763931326180462811,461828554846805744978694365,473913975381508598435877086,494455678061052546466844896,23041778044314926414897535674814690,3723878398829110705291095970019,113021456613,3050424500902124420003460845801,116243075306,3733781910583041524623104545004,24989077512599129068293972283920621,3793203039553154290014651683054,36750364204313750999280,461828554846805749273661682,3268312835528038054057002471668,85080896343200216257398988732896514297,102823137531,30830500685095895032031022117589247,113023684865,110874038530,1709784646780773366659653855012440492937477,102284431622,3773395991840173693419877044487,696981374102783336584288512231770890440968,113021522185,110337495306,696979375635865440794415236090395668844812,478750269027835068952154381,484784271504135513069195535,3723878398533872666537954611472,3070237586602510439716137668881,101211738387,3080149578105511013968670101782,3783299521305122794240196153623,470287788290532664729211166,8600633083084023788327799076557089,36750364151517326020898,470277161668759962972721443,67797605706495997883648211980384342311,3070244840157428127491185905960,24015571433298488652639064568369449,302266581756288517379789098,105505788203,461828407236833154376339760,3763492480381354750471275680051,10304702164991478401066422056653108,301056475002715806500065590,10304702166201142054406405964435770,3050424501049752422387882791227,111950074172,102284038461,3773381483992414502928971338046,3783299521305122734857978089791,3525801946881099906468214346050,25151445801896717317554086385226051,83493556548,9817300338970708342938067867996487,102820974921,3080149578991026791500423827786,3723878399419406515654096589131,297430878405763610013012300,3050428136091370625695795515725,3169281252668854067275066937678,114094805327,696981374102783336584288512231770889916753,26043228021892487421968038046601560,37192671561568915329370,3763492480381408740881655828827,37192960000856571285854,37488324078818037895523,3050406367162458202950262493541,37193104116044647141738,555392668548685884668290331002590109765996,25475914766626949163754738743677295,3723878398533908730519077163378,30830530399284500837764638853992819,25151356598886822673028006196384116,57159562523592106204728568221783953784,3179170265135377921183987667321,86177976698,301058836456188620449812860,24989077542822864908519858592584061,70456386216624323759461067773664432513,111946928514,372358007887384040822149508,43204940494870398008804077117526118790,115170382215,94768238984,461828554846790351815905674,3050356800613450082208637424012,59818018515166774244110451217749119376,3783298311641415349487571767697,33832208130014993213360860153287059,479948568225676996370370965,4288379048182891887777912721814,30506011848043778176238361639555480,101210689945,24989077512599129068293976579412378,479958604479581744309408156,400169500385016218778800541,70457359891139638563532955323616924064,110873776545,696975387951878086046353748768250269405602,571733533401487125740041675792066562625959,1399409259674658869950084710455682775781832,1747827821989295870412966774312010400829907,3733781910583005487027845075412,3050424501049680358194627776982,3773381483992360453135567294935,30506011840789780536677421982454232,25475914766627096899847914417197529,1938453072505124126963317885607733932200410,30830530399284500837764636974944732,455783925748717205942374878,25151445798269497118827035401425376,114097164769,25962752096817538851023880478790114,696978715322273227601225813210044405649891,3723877189608053071699988222436,3723878398533908688737902825958,25151356598886822673028008880935399,25151356598887265412911171535933928,116242878953,30830530399284500837764638585557482,3070244839271966393151471260141,3763492480676610742045980365294,22068380834827200363113491885986287,3783299521305122776637540635124,3783299521305122741453168022005,115169989110,3773381488715303467134850044408,85080409535686973115830726668577968633,30506011840789780536677421714018811,696976717179873870962226688604107300966911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 933809386788863693858699650460063306420247992450718448243218920086369015418527407249602923300575882654113189545354242303315769476130360413435723328173152232116769390519850505050157000120969364440035112711448825240034312150282454451614512074043344587968581707259604593416514582863698011977278668583071566017640300690516501882840817716186695233918285056644760185859861869925181086602074393158691306283530876155052173213699421427845845652498488074714011058554823548950810727034104704881900711345978975985778825064325982443658942591097337877273159709469171780318923870703241675416070608803603611136503570620640834698625475399742859223051338353635356016849032227860355073595773088597774335635830271260002316220987834190161967381147509950754069874242916992278504751122353856681409262585307609953241651507049556589286408884877464031396368263509107307135698572312289023813216426271446338889267666339611315579029778837685741754763531683782027289137862652448461929702554268349954392985591088508855139309042035080068820105012865576707554254216604459523751666315106225346138685121535783008746490596725608069192140030087765207840333289343207335889862723699877616843256543651042275201619999832151470447070522357810188166712571189498190646289416039151819533685708527137079158119593982748702134303537767511131662972378037868641021603303516854271446640504829500769624060487059787789099347037468168246392009922428815340509371681270829622346179771544559314889035370205609698686525528536122398368589943216669022967731178311903118141077456284140852687833435126548006063503041150796590373982949070722446258302595495738297889022239674972031968515106010800177265065846395832956260425818996294004126868720939518242779784472297956862236235737578085677130981044857311470811967907577162769387876655288469324245897716750198015239325546724476200172990491765665531293564368266466622033294046511570100389161333016491336639695513934475815674009246344700615365524716899971199544108794924003630939003022268794429383699523233036858883768211246171513690951727782053568727619309094763273384746823074540615632706792706456865208710470236748137083854329210037633610058959370248507607672065383946968480036723149642671433741294740763905158819453651314534709105591692148392578503182614373687051835356289564953285596867969182810269882874885214557764541744989841048938522499159636936654012163354024057435601924663300065171737977662905106684929121862346042765878716308789133360407428004587889618111939583503339673404992039633950562546829782350546500261779209478353120231552680032293603458196938019869870779260618439531403533431749970714800612798381627122755150936766210668499565762502582179805067440906682313248119364579739279988918347353209649174441395975992431311383205052971669590122404192307366247397977860231546194473445602178166373358677297359241930212189486760653117897872289567761080599633418836816875366901563370873911676659031477868243580966518336888383633296281849557748914744520928988725170389940634578777550492976182799801512110222499632228959179415084500387592090746119853767872835142550350731658983082175672577268580511654038162077772595547268731622334886432239288528687024512767512551111712643973374488642971379905349785327616088723417107969936821103243627746374145899087657816826882000974891105454395120837015716017520753830411776151414672817819450128999738420504441544666261432716246108989905673262419116158700269700082269960159619232840805877552857970662187783882163720382478264503831856296639549831794306495467180443391379968129760705495233221594778572373455415370622841470793239545568175532658526513839727907386658349077630173064269208377764599685579596546892474887527251092089103097443019523414290998659222760505196026608157964025488403469337779922983077692096278147164458450203004610874103563848190341174946167719994209925115202170795763812686773645503318601655454255389391017333777232659266181917117777767658848288009305554194031048336666193567356749776394636522536649612990229124210537233160700285635403924201249918874483309514408134032440016714416734521627731961210276234292887554)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752060549764298616000473764409,253892933046530587658666959617190629946,102821302843,696979375635865440794415236090395400507965,111947453001,3179160593728676871368181158475,113021063756,374776154674522877107835471,3070166259093691429063660081744,127895220370994013727906730510039206600894300590675,3050424501787622185336264856149,114094019163,113020539484,110873252445,109799772771,461828554846790343225610852,696967412583903376551116235834102146798182,29856974723800044570495402229895799,372366714822651027402134136,4080405121582948001594859328143,3080149569840360739476367479440,25962752021863695313052503131984529,85080896313544063617944993504364597906,34831632655246777520788,3050424501049698372594478256791,111949288088,3070233959382329738058779628185,454574557099129818909020828,3624823851101936661010415194781,696981374102783355927101626065837685215903,83086648750900355681845256572353122977,374784271350003903954096803,9612955464063916838501131592525276676139279777032563298990,3723878399124258614864468775601,3783299521305122770042350178994,32470161148251430589108,25962752021863695096846731642180277,454574999821002989960434359,37192743583977506771641,3783299521304906568672933286586,26043881735241000870702729293337281,116241961666,114096771782,127895220419994674564521869248765150071068923040455,26861378024972473799369,37487062721259958670027,3763492480381300700669818606287,256314707179050564649095888,25962752079892577412450068075025105,102822351571,270826244341085788651360980,3763492480676610709047746138837,470287197922664710911759063,459410703171527897864082137,212686865117708156677037263273415971546,25962752089563983969364899496497883,22717170333583424789525594193957596,85080896402675740690495679971961869022,680637185043761743939122031412482794525407,30506011840789780536690616122512096,85080896402675740690495677771059335905,5709671416650001142840272022768066078206071522,25962752094399687247816819125555940,374785156793719442012574438,769331914522646339738701657684463118789625988678718183,93912587314548232383415569972123502060903932924649,93911739706561598485480682906167348699193090020074,3763492480381408751883483222764,10385831803405642649075439992345335,340930363327552033328272121,442485446296811935570006778,442483380261475680100225787,336094069753274360757031676,336094070185633119124132605,319167042135229309839872766,324003335781555780356018943,355439244482743809409618688,423138205676134613663027969,372364058473490014717514498,454574999821002981101966083,374785746963422407639732996,1257898213499540007081870234373,1198400920284492276967687262982,3070244848864345375677988147975,1257898213499503969488221246216,3723878398533872686328894493450,3109856503562975099229216084747,35049271596843900279592537636475660,67796956609947007405797159546214552333,252583825181264243213455123227094586126,493256788495342665231176463,493257378863210619048629008,4209121874843481996410426233618,4248692427096181505826641580820,4169507793586349827613654258454,105503953687,475112864947218479671546649,475123491568991181428036379,106578023196,106580185885,107654648606,484794307758040261008233248,484794898125908214825685794,108727866147,489619974782594029768020773,109799379750,109799248679,109798921000,109798986537,93911918134303916669397446687233773759504657453866,93911918134303916669397446685167738423249187672875,93911918134303916669397446689594957000939480060716,4863988760683451186,423138205676125801732084531,1198451700629332496592531133239,295012731564541987458782008,35420883269812655395642,37487062721259959587644,93909598649891650353793828678903246513178930352960,3070237586602510439716138193729,388084079742198385351594818,25962752096817538851023880478266179,2416735833167861145145346495300,37488252071820866032454,26043881732822558899625518589285191,3763492480381300689674971222856,388083340809480362934342474,63810651965122397204138449283530167118,25962752089563983969364895201006415,383169562539996314090547665756871221550233069853807465,10385831803404903968651367227888501,3723878398533314149815147074422,696981374102783355927101626065837685740407,696982703574168056086794574960264981517176,277154422952952319775224271699651990396,250569863037254002317148130494045098877,2069153403604909313644324564816465576989566,25151386309447765522154606459917183,28883389355890008650011861386040193,443691420259010822885675906,25151356591633120091309052928168835,277153449228916991009379161167478526853,3842681951956134581177951196038,24989077562165678022353925388538759,3109858921414632362678089487240,3050424501049698372588841571211,2832520458062155433599218324365,26043881727981984815934859117728670,4549874753373461475668332866597104210155803554,22392978635996709780170508754621348,295011108088942715088802727,3763492480381354743863736439720,275661947511497510402855849,30587022593430725945529299947525034,295012731672674566862410667,10385831803405641748329126239179694,422944090216659066590282935355354573110126057732832482358807794608,24096770406033785638477357816878005,25962752096817538851017280992875447,277154422952952319775224271699652514745,3179184781248089192591434486714,25962752021863400093072131648689083,29518339723916216669116,24989077512599129068293971209982909,295010370201167567220511678,276876335278945732292907968,276876482834883922386097091,696978715322273238481558189741706977776581,5709671412658179197272943989601627464210355143,3109856503562993133419739550664,3783299521305176813237878625225,4120019202840044132796371833802,5397395620408969733193057233077596967095440354,1747775316915128980677936634074284507206643,168822178809387606603971444087015478261,3763492480381156550297638573046,67797605706495997293460516603259196408,85080734113695610434880810926968804347,276876482852898333780481020,461828554846816746537980926,290175845820747581702444031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12411292602320267051812859795257419730071818338833831332233256705527279225491563228583454769289811578734684864379369435876537477332308982757945696656186223849628033091985388122138960440512240662287615049154586887374151349214975991525619810360795931987415730964817642231687564974954797336673847006582970843526788830873125524837279957636783013644235711711410385249124737615793380735566087971076800451872517566731754822536553003294568231550422085194695990454087664759725982835838863218699879581333496455883512586768682192060593925701409772860631649126826178908621628714931722390323441108385947930452339946047986681809335368436390208230605782658387313988310776137181168472009868853282873985204791052653902652334423970731543289150381380653179488265431899974018548477103681285738139916173792374970568269190378019487395015391696069040034330392762235523385760548291962764968237873322646399711558258144860791574951649427099303642198713923447258893562775470335125688794165469111077482542219786405038482640689980268224661925567757198036422998610825587443199761382335735076182589641981847436548248558325733144713258630531711997454454930674610571990382127559122191426739393589797211228588164816061705173104603801200184898169057791731336547532845447811464421889394467279761396918469662014586122750543608038209281676640400906384742209736053467344867063587213643318305945342020209585892751185987630152311319361508257839781489912795376617154689082773867447084189413712232421081076901479452466623512570533902041520027076400947471655588199055211675799788244805929120901778227808320554240733757391140194803803593932852510251167445147072540245382323606530447435712009815638543728848065587342515513690012413358667334322876918362029408847045972156445163123606854430498980354908481759166429448524788107885844376673648520466630670488990923816542538146241511069143802174450647852414050169452430192881347430583301031485267003376867584823773162370460989228955654335465466725809594578588266111231418630600337590667617549114821754582225968812429176671253116493789894985442855482268130536356706679138269590669669545396722040960019747270919282338424162597499754693675701325080910800709882116943151553563538463824713446463576324021465724000475373555717468105485257549549301088036349815831531527331005599938926384825283415903471872074491979166551473718187143220723287045630833896756908385403628756039647475747427871064395724204874692474560521681962222322566588254916027696859732981144781845260800835758793407182024961001403607371394317572740230254912913976481822448733602945225647243876906065541656127501393189951210148887332205929512015210450482760489103099304169258763244229081690015664084179419845728826545123692882237225314415212171833410111054184411701184503579349058761149335917843219423709659655209872681564980745641448895138557186012432356851527914964626359839890216757338791619926243296954356412499269768328814706611745903437024601444019883695667028293218251247235414581157338397789469220966206047079987285169142618906502114846015443933824437504748359826060926470221112056347845868251207803329116792540876980173167436681258605460290804845609323961407864745939846679878763978590327934485677830992884917429467852817367398286825595149052465458856077226625419793253870737248288320804023722585529042417118147153734381170445323066033351686905037324549430999048014410534057149582174050824711208576768784374369621589215719598319559516030888370244353234082777153293371528286421933879440491023898842040940946255755573350939716681070184638233962497842926197705639950164320304838592139590895069)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752021863400093087530717975554,102820189187,25962752060549764298589608973472772,3050424501049698372593137062918,4050661917871631396599383659530,3050424501049698372587767829515,388084079850297963568534544,3763488853161210035830299431958,51628990873447925026504129125083295376954716277762005201622044,23204334450932379557535878146888734,24340010752750362402902629859857440,658861770069454310715328574237959507874851,10385792168764824173152388099904557,3070240004454149668973682398254,3723877189608053051911195857969,696975391846130435672271264922239427548211,2227012519653604516969650643044061765899316,25962752096817538851015077942563894,374183153098463745821511475211967241250153042697917499,3763491271455481086042254513216,3050435381382074904257051628609,3050435381382074908655903446082,28558900518836120726619945607926852,3070233959825051595825124316230,217632326569434120623264839,3763492480381156539303864472648,44214974365898902536844484252674918008472383722570,696978712887878942432932536411244400219211,5709649621959030277442704766348045897815594060,5709649609331364317484795047924269582771229773,2416735833167915194939288622158,44214974365894249751705042562472903095274088567889,17039446328262478808116511819330506884757197906,4120019202840080170391631828060,3050406367162404153156858975325,24015403015424706445376282373133406,3050387024349290319090063152225,3070244839271966386558696985701,2466271568626570575564973413483,25962742176372263129407868882031726,37487819466748268156016,6302367037557869247540724210066242206262953684387772011638,2248773312146818621128288048869790425093248,84415795567531677508404396564602950786,85080490189924980418096507144166085763,3070232750013770233668269216901,25962752094399687139728229582410886,74445774203715786664649797383481398408,3723878398533872664338930373799,459410703171492704633394345,3070196483124643542324197758123,25962128094038823589387852846208172,1238086335248711590374569448621,478752777568851908727477423,205376111180557190199366586613709804729,277153205770623905612335743204943074492,3644650234838800546445638767806,696981374021623979145520266242244528084169,3109856503120181183866148918474,10142324010852117916111627854058703,196735561181581219042491285537764316370,3723878398533818590357076350164,253907698650631610280138872415893886169,11240925980013503218321963761919383343251363048,36602663981589582615786,25962752021863400093087526422353132,3882326258719940343936451810542,3050406367162404153155515978991,36602375751210209678577,304682366351142062699189491,37488324131594596029687,3549205980934083833,51652612997558112589050,35421856179289668883707,442483380261466868974720252,276876482798848542256010493,454574999820961199659193598,151133585935835589569189119,372357417537512892522468608,459410555597559907776632065,459410703171527889005483268,454574999820965605759784197,1238086335987392014447333905670,3525804362961725590651708675335,1267792054142494204109090362635,24015492193048044501874462109603084,33832327020622881016240913838642446,20608176124192823071773857920718095,5274040587752291319977939710022928,9087618921352024811390322480583953,9817805452357987964935145191150866,25070296340730316931745904729920787,252582202588480234453816423091140695316,80427868191265308566993721445680715029,253907698650631607918955630976775787798,83085512698250258351621328679371314455,236630168396478300087043061359214990616,70456386216586847059251190246918001945,85080896343200216404954926920842089754,213351479175056795790732156204454548763,59819560017913150879960194246011720990,696981374102783355927101626057038639699233,696982702843496172789390761326740383601954,15612209517943605191394862202922440310777484579,15612209523925131172426983630989572082039035172,46773628239745643809881306854939173011306607482149,307103759765233473282512166,37045548195469024040232,2416744297419774144188359546153,26861594155955160847659,1677068371670753600593998911891938563757362,26861594155955160847668,696978714916070380360382073191302124803382,10385851610443466499399507460265274,696982703574187846202461666431055875577153,84415146312492507355898273542662559044,691534862065506381993547226121776928298310,37488324114002409985359,10385792179645156549684050672260433,26861702106004627690835,37488252056408372057428,461847149182795861154796886,696982698705854903083654755735878830331223,24989077512599129068293976579413336,3279016368751088986,3070244840157428127491186431323,83086161893841705527436692252888700252,139587679539010991618061380283449617961382667720032,10385851542738602978499239236572536,430393531643407235837728122,379621450422038109479048573,3070233967941727076852239111550,372367009952535204732900736,374785747035486605189780866,10385851610443466391306522017338758,461828554846755158048347528,3783299521305050719057461843343,37340209683300512241041,3763488851832612035582506210707,3763492480381246611295070229908,3763488851832612105955277444501,379621450331966117467985302,468285033373239776586210792628156408993176,3050424501787622185336264332698,37488252021223999968671,307094019776339935257138593,290175846847588086878770594,307094019776269566512960932,116070898748993955215152550,10385831735698269488255826411165095,25513133222168874695677458120313057114057592465028437794133426,85080734143406172115689785660422919605,46773717464511158394721261399979636542615818278334,25962752060549764262578407898846655,3793203037191682791815397774784,8118418683455551148594842659000388685638145474,3050356800613450073411470661060,3050424501049698372592063321542,3080149578991026780494838076872,10304702097283367658654854294574537,1693330138695022187753662765638481763603924,3842681952546502449131768649173,94229992918,3723878398533368230394339825111,305895130102515090966091225,3050387024349290323488914839014,84415795191143498737903122121601783271,459410260377623521054332394,20852119730883443278916752758904301,7133802972878181870,175073382624694693203218353991956906846391629414936481982013975105705228965215445006292467,3070244840157428127488770414068,3723878398533872686337485444598,7601540085918316944759636296580810372331460348137475085817,3109815400085126236027799541242,3109815400085126236027799639547,45749042318667342386685,24015403058946036005546125238113791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12340750742509087606377298172832576094131155333578098000458203247865436716934925169687819301187205890075071541864120180524697087630194375259020262410843246414102722849845522561957589199526679586277203441215385422575009813806184114399411876813233876971953280104586063482917610211175004447758431358069344335095801924563585557630154392829396533686562930250611784291629497973956966736314631503956701949385618238762990434692786927267380567601234366046321215727155373274857887065328612916911249337383020571827645696358192768696412860657841459440902784111300663652997422910134156364405927151895511506345402248835060612120056771935943075478643068636758881346959067103638992163808139635859715429534743464294896991983552432115631418228460165801990653487679279599151393528087302507382711256706828386624758919568362593863559216344550411403090959573700057590917120732800560841378856390904134657760628960427327425375926643197705548616353982359791438373185604848317237429038403853514797407827554541873126746741962559310052814542914745449643054631457009551674952738676513891182163369141180515592500562036876772241383285039022860811938106566022268083399916205014396192304821317029889627629679642536703746502163000208230480699501085851468555281139569646362500403604709644530300767845434571995834944651263826204649621868460896558450901541724429103202536627943012808943421280165095695637635617148787801552270810301771399883031547972270344989526838269681362301125276109330226706013438143019460514917335805349140664158827400204863514642895251361298519516235789449708682322650226462590205721090878619528909173282397511974902076426531920899734423678309946597740771068535390950719115772578617522406163163064895196452552729181407394176683182122830580859201198998714287296422688813427740419145993520776630634764444971954432210406486972623309517229817543587037089189535022595039860824028425078641366018809353513214294076279005838342988194266668915335276551707513708036581992790261358278519643181733426210848449065635976636354518802408968234570273755535803455969509988434051375473099895096378515409024652068411952151693317471127816158201645421173444682961188550147140211256632542725929778210705284011548727423027655217233768619746546673316664291341029037045134594715351678063890372209372170697424878722402303748481771194004817726780282712209413253942553860135799792722073582775817155640922962093930074167022560539244031053815880142111137023276160349119594423857448158852421453273828556717620516365042112386156003746983690488283395094351640658000949928046912043680424380559397206834129789198109194583866097864763353044588150572838419162250338761228477704796067059307443476760306656952348504682343521433609250282735876166922974255214693843587722620742223693573813121005611232531359882512384736821688825710114310584695513945807829612870511310913661898673182254631661320525579138027989870537298131463434240741645310087536071730472825401813460641005232423481864115467671324606151294067097794237697648900255601412508255978693447903115614821124950112181538838316569785578763458974785752262387070516185179754645199875273108742530334404725996034598488721136027432937367330204145770436616769493843732107864180292660299209706857977331962510111094430803162388103713207892495541220944474627683995050083577931433349775458189907458794790649932385080699949692954503321723949115961431638777888545522103643615895622909587626786060081294643649595277635761843407045600104398632553440741009566150196206312772347122284224364615154713022911331660434908789534397136254810345954151172712216679820482731785319736638289311936001465608249124184886893134261219219600885697251543336116123942028863359716)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305122741461758973441,3486301506421700763510507574789,3723878398533530359980925163015,206045106723640617574069505171582653961,51627347837666607526849318649415292888933196456564614265705997,51627347837666607526805758518197418906756876193128243993384462,143603999441815153564401099577179187469601095161359,146527002716476959400808469242611753508912960247312,147988504353807862319012154075328036528568892790289,149084630581806039508071016439873729135710605448723,144700125669813330753459961941724880076742807819796,146527002716476959401214567982620233851312723498517,142142497804484250646603513484471384792344925869590,143603999441815153564807198317187667812000858412567,149450005991138765237215838908044319548224825333272,145065501079146056482604784409895470489257027704345,422931233486164855803286635933867053237693912666202117600939546138,528258590247944806140431786228007427584085215668844468864857347611,673073237361243726457152889033151795086850723162285404754259678748,51627347837666607705277058309467736636539025339410295499658781,1224294449079408764826193017402539925504203532863215134,28382434629375283189649452914726982972513655033018948040984992538939233824,232508904483842320693175432094175590589466136580381425298581609209851138938403,6302166484090162106079144797170679793918631876450179126820,6302166484090162193198074596913502843493278687865017144870,51627347837666607705342400500095956698410658942475557440525863,144700125669813330753628307279662510341821895579176,51627347837666608552808837645047353678409881312338022303471145,422931233486164857995449954297599949059273132746189327856002340395,56377825827973983311404,1198462580961709028253224441390,422931233486164855802796079442489535695328671393138200901912303154,25962752079892577376419072032871987,85080896283817785163665322033730819636,643803781651498107510304052789,1188376584840364494705498473118862945096738767135512121,3070215825937757376390993778243,26861594019615182001733,6302376005695908629498081488604881271121713524581544007246,51627347837666606723908134692250168198274944028602496071112283,15603408449795164537299069038724335883544738330914489774029239265363786014717261321825,374784271350003903954622051,20852842771282268052897047068251749,1747731447442142249252695153014073373890159,22717170333583424789534391629158000,475120244689819433395426931,30830530399284500387288126004827771,10385851600766894692003453246674559,696981372966463282975253967034955984934528,11329769582750667774235263682735889209768416904,30992789678531565876379096182625955,37486918606071883732645,3783299521305122723869572929193,6302166484090162106079145040559595037738676963817194559146,22716853391916786698027702912456371,51627347837666608374381087350521698530334488403264584181487288,696982703574217560394166525173456816281278,3763492480381156550302202992323,3464652664718662519697728946657146688846991554529928759672641848022739,374793864665728548914566871,101951202777884420396002180584773601751806780937944,2248670961509706490331322045985120718821086,37487062960954031445727,372358007833314454061356768,459410260233429169751365346,425564321925098646422984419,2931578636846685117654940915428,2931588309728621241824291493606,1257893373811242338514801825511,3070237587045214272090736465641,10385802025136883935279261779662570,9817855003816565987181850761926379,10142353746806848819267174078387948,7302192384999163925776390898783981,10304583290099183026836451752187630,10142413171556249846133802480867055,9573941134288273868821874663757552,8276074915343749669611879468177137,6302166484090162176864520984708461433249741909234704127730,6302166484090162051617348467876853923924307564159408838387,10385831735697826784416854743258868,9817716331555491848114816317953781,84416120105873029470470410794578515702,85080409535653122159773757137777596151,85080895838114635157125884663571355384,206705258046713362281417404018794927866,927922373769325798920854030200395931908882486769424124,153551436710386915750319903,1372183347169617092074562097579010061801282,4090226434055945436083524835140,6302166484090162051612030501109379667402999868670632826694,691536855745240747478556471756207105447752,422931233486164857996074309814985678671267511178137815425745098570,380175310703648249740319280444387830959365997758027596,120973865431409695954104157978013636432,26861702297321798932307,206050948493418188057363598731558295381,2831165460022462600251538263835514321711144890303224989660698535718196259555415898,2047303561842684755108614097231221586859869,29856974723800044444341829394274142,1267801731894731082500184086369,51628990792626883099448102415689823395004138509494522400249698,422931233486164852879971281528980605566669943999540787137745196902,10385831787687245000189298854500199,10385792121617012428144619381626729,3109852884902137712962876282730,422931233486164855803286635933866890968513563138555683823736264555,3464652664718662519695534597620724941327631569986497475248070420797292,85080895838114635157125884663303542638,10385851604394557576544077440915311,3723878398533872721526152501105,6302166484090162051617347981099034317207015852027431491443,3109856504005696956998245324660,336095397918854265183115127,70455412472758985807693058785398691704,379621155166037741365794681,29856974723800339592255804840253306,3783299521305122776650426029948,24339961177118580614634365438302077,85080895838114635157125891260641122174,11463955215387204372999098729959532950688405380,93912542359150880794853503021926687427095868774280,93912542674934247012743357551285932876205737154446,8118418683455551148594845020183630120461277071,168826722296956065632335410431887054737,4129919095638926508367939770258,3464652664718662612485910362150158235741960000841949727358276492105621,46773717306586240691852218624334817233959721375650,422942883836043569089560916217403165954201968418076503624876038107,51629113278518191201313529093238996247002608217127789807310819,3464771141448671414854946512930717643970005879530920782149800609224682,628645820816498926459479030371256463540010294772997507065041393653,76738991254134389039796247067680256345210323833075318873888762,82961315465913011866569190203891010046411643200952694813235199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 38455835161350973972300937148240377289653152698791075910773569369948257281694359563988010322630388743111206498516771624158185363315033634099063736318246398249096945192747186797554156880300890160936710605368435021884466159299817703287637919614941930951723004339138860317979561833448085896026760504386738683858403406010439790922682056116959297246545258722904778866008651583568742950224006658364863643166814361455245225294852831514049787824569685033343655109780654759448231630057876987100297458430014897459612822150057349882248824288409179231956476405145110370774982632110219883058531244019919079122589547706649154343189147164487580345203986758448766167655663114191583522640212399273232194376364534205430672612023104120394865054292531192450237835728327326306264452758623011629671874956049643070428507264875822186640887611099808359513072188563633449923949796573971547460760167443783235199695404825393952695280603354776584176253889450565951531102646517554138661092367624129260412635606433223943014578580508379002693794245698844334958318224997333374694023988783336086135973022562918579114685477074714898737633730078900570917400396670144115738716955740752766713266380207212512008756398802690651813111064353402614472486466243493543014270720326051544739943004404490257721333862669930627455550960139667672294532613478795768141732480508336640018762874246788953967936299349849743206210878681830394933981403697549921203992260389896225134311922624669030259482347787328832075204912682951277518123316764316047430337336320838262377230503266385069893390519448445931629109802292116533884776308264392686210443510952131193370114875888168770727276166513506710265280589552068914961437250996134143331929494465248032636017444958122799076576457796882233811808997280926877708310552209947754385198424601113375916866742264015274922538669406504675212233919035551825475086769271154760622079341545343773804555763894778049332251637205907438695803944178429541585440033687469778587885402674091123803544552676859438810704089140220138397913577417457853306713065228833216029399649040199179437025580567364076891611808633136394921958562380265359563886592752320872408819652443006963533597632902138652474278894401928234770377221538558798807679499059563324896174288607905843566871149730353684222167758899333130378633918444468990846749862429749522197455225880682532489709462907896370486517087696895584538862474147614140262263005532900802507977011325609687343278960346327173898701966826298580609189867896809087576839663121761835061307854846962275543801146616999974675158382403927537296812944215417861089531328766319037414938548842767453585793449450479479861880463366048262979911039086330667741407428737221834816713452273170881730768815504448388284315288796166933428259044769513670472122125280487852855102155829849739758944813485553733979682060510170183209792131260937992922188818216711329881498599018431556368311979516083167650033132465780911083281621527636747687187431217530987091011351789503168332111060617239226054717059816049695465357301054514349101678487991833481033188996170588498748721722472797879064612629087435912585037808845531758750569609675088132236105127808847723170487522278844642717290692664880376174445417494784321763490201798140366679329449609510171817989759626875765213678009474397895137461214078220380728354960725052177922620135798172901842548150982653783464590382610657520306979842049839251818841708021023453971862736355111864107754999985595714416747043681469014)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5567528504756044624751948131690926236850266519215637594627854564071426,37192959791947214526508,37191878787283050469429,696941492232277951451603720975364631337101,277149067753019218712570960580185462967,301058836564314606005328058,17039446328262478748656704012184616183400798396,14006555826428095419675884380261923514299488690,93910044675688645365398481947213364546063295617460,2786653344311260768994108426410223770383928159200259532519129449951905638525376950,10127113704334950619196780080748165732237146098005663553977,10385831787681637027841510403774906,3723878398533872699523302988227,508512535560090333634438351586733668027001004220629595940785953225,3763492480676610742041685400010,84416119897888222538150001747999332813,1257893369531489613824693934543,30506011848043778176238358417938896,25475944480814817207829395441785298,276877220794718876200475091,425574947808184233476790740,379619974628471217819818453,390839825546617116304959801592587209618457722770294919122887057813303145470429,29856974723799454148540266781776351,35450833889781054274784601644322968119251337577825804801342190856257608165,299844891680778949317237222,299846662568260596524947944,28558900509164714061609924083751402,2971186667128732985183248456172,4995971333752116876911113419877538653989444077,691536856232048340511687632346929394358766,33751187473852994732888147575347706,190000304572735095151575618528716546080243915067793939027227381149965579739275220459133439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 23692217857090358290957800383204493178112263528797394660165666308455299284258397464986766898624934002385868195467070062154839306937310457032136202867734304442909672602562219935604087455777580211148859624214120723227418770380373906105467771886888586838322722230030428949236646627114113581889135416829457865227500804070861455447169641269299189271766240854077078724030490438988295700082975591222872142012305451291706876250910562403121526145858368831142349541642521100168356041635256458319549432388815742079317415398950038943708335026260868033992686379981747508738860944843403860388494345057977895807510836402528597020611363204193145557381892809018064984821056189354369884766972671751719433537630346962235671391467662109664171899281524254808670745173476261903461402786953246547088630847825614884849274417794091370389039634133528836559288812705369745540780522236679038001665375493615101270546862391446087985811968371293734678363738714865494842089674641008985992797991468004284434752404268978230413980980201542043435091911984038778287491820967337213605193897042832180008611761859096321744970392347404907291390742472517876993998291596975637553345052151896804753739440932096742940694616756631418626451142816988774266546442683847847099723525508586322611146934339803093445109473960372788991891806720783374191020901753076810161540435634990363057830218840363415675400486621040982702520543693114345709750901049601857710202064744405551171000064891391060407924825385370738095607601577540021774624141828683641776846448786316344123782353449048443755875517711143400803725356365663515745177373007990295809206630419765860105657203565012586480494700858737521581663306489903786091171892202163894308062054908749896635117426383426877279780838857118710709402659433590496861816891786182589670143960766709348079235475998116207273122073188799950642499842797214187734279198206415074044590320834827298112246123917591668601564328064544572204737824954432409973599567521621946388821887022283691849704376559551335693325716824130986296567750760290809165004812529501691257498131133447099488484901919393833936238160069891155596101397590096208756672748674133489755369675181051097521320565661557032623085229370086099931873050814241090134488953113755162042594717230232024875819157489086786732252684807571648835795112192312988562837264809963995828031005433918685786954307992712130635850656317167221296436433287484778746495752798428969641842642568585733389280335236231312580758882244630901778249392283647544321794965496725951337813587097263053121686927598120005189225288987063798157893716020199038507754434880318157475499850325427415926756219107962022987108156399730448518916507195207206890418431588333486961081205462194192535101559864506327784073259667369887993814636103459421641701243410825016078163264653178644576449357897996811298077112827227054856620663194251507007143859315940181694146313801845676092672810578306821311904567568488464570318821380242982371543796784211427552)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28382434629375283361363795530970510070368889663862660579130577396101749259,340167644569245699340101132257089975374834826483923973135518687243164398590492,41525058277010006429900728349053446341815996968159680273595417885235419681,17039457217298220089941770164178667458045909538,46773717442720456406283881599269435939670615857716,189998847571065925854772428932285864407860297277617001872226816256780683022805647006767677,33751197348352005741411744967596606,51627347837666610069357527755440225026279507221925815286798921,1904712945531636296059225122124995010111548510999525836071206418003693639712316005,33832327020622881016240913838119526,2337507670653596796545680415337,284086703297816961370299378606359153028301531000882750232651130345188550187634,3050435389646198234879079258739,30832986472322295404128696368667260,25962682755250377431154673724070526,212686865177167964631703080961911331484,459410260233473144847768268,25962722369331634563323470496045773,11463628500450274092453437948185678960545471208,3050406367900273920504092859134,47375814720003722124132,19064721231138021275469046113584383467052982220988789692391104466185347280369299004266,3464669120166117500090927676484238723182109555945154749540105919273835,81960142453624878766048236132739305307630313982161585203092332,78746266365106898214964311948056980102585907994595999532489581,79750602642768767137178038255770206729162284865710245054552942,78143664598509776861636076163429044126640081871927452219251567,9637101272050692382740119287914741378370742566599818091376,9833260701281526156609987707389980953873941174239319169905,9931340415896943043544921917127600741625540478059069709170,10029420130512359930479856126865220529377139781878820248435,9735180986666109269675053497652361166122341870419568630644,1904721992009544800023527858820472990953630443957253500833654690240502259861560181,45169180348117432831279436230882651676585555369791279675258692205181442934,3464669120166117500090927854911978383234553303550983632385787153226615,82161009709157252550490981394200612997631987892697749321751416,3464669120166117500090927854911978382342067842942872538951961104784249,3464669120166117500090927854977320573862773348497065338930692183333754,79750602642768767137178038252768142682546221581340478918007675,51627593042941652239723931290344536013879369367186607671909244,1047131988947579934201333110087106848072314200097985196178366896539055630930268597305299671933,232510008790227636721622130909844098502012207611245516863033048104326057171838,28382569432400834560744883180628166673932172576403182349002042282249329535,422933242207778015147818341656083438406293770922357702711256193920,28382569432400834560744883545780546773278367564177785199049071353595730817,3464669120166117500090926873543064070937543228327232727302745320725378,11748975855417007781891540601521146376691856818260230231390945782263650728208335792286616926559110,93912542413597389217462656299106605474781030816647,769311085983241382833181787832632101289126006531005392,6302381995660458465884826713534712926142307321456253443038,3464771143457540153572159634912915887666169656361270202866624950672383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2920109730035763338569095945116655575366527866535048031957078304799946430310130275580656268235518572086901381274941902710271280920940666206190712714621088604898000151932710004173626973010538171879225643912247642249408404152313909860427504719768921772144381899565852827928483033385047101467878603755503950768634551729798101207733792947513092273365594399370427106368648365003918757613706221864667009333466766232773357690773903287580289734066115240229300460054363293177529286202208507134489773447086324900667522657616927557026552409826980726533460633210097384726701339019686154871830991730734810205172350086631103667840141272065231753354919751427391369382045968250146725143258204238444672217513195832277989855120084077957351886367698622534721600538627687810182744290677399162481708426109070657552594701271905452013786374152342062909202481129821056014720291004938700051464652844019283069501527497987422679597226572918166338105299493626744827101483032507917424970072922844036288926761425629989012476682217514730525107096731656179211829847340866490332265787961230594176358649887765398906489144746987665318325669474037444399008524094124548244994391085179783049510967764829650003774279784368847739688228898266698143228415893254783988733508897462976722035686791761752867876900023103467702073715740047431306654089016770201418035705096905777841324914232925014326542698205685002388278258306079783350000479371490486223650569078770886158828714022028792951256831011270585169101448147748219541304259178173510803403090660737008693809878544762363268998204038088700240311700243485184906737874467033160579388041311439414394718836115371686079747630826167103736594492513337524857364814516675225721082295215922251475961579022292634228146702737440461712052112301706537196845839591516750217505668954089219095597196570509172715976157960165217326764702264922530478667604410143582725553776340831335147403033860269166139589389050870727504633333550878826562362780274685212135185668285775034931816433408063376440969952704942102163282813273797241817618387777295217897289675867423511533923767220652991382716985248312812383907593742457306728118618833075319425872240414661837577888933044247149648925874229790977998829335840657089873773530593138221375670619061371674439570926126468038404458853602643975550374899567551561947328242416992856192177187671300814106144752410069129752226091813655089820393535707997530020175587680096552906260394350315723465627695528141256772340645378906410391283355264732305888081629321190420650413025232361593075332797017855799709078869562880785040895236377984155716889367749796709918920779431105556232047012975952937998438311275408116641299051766939695762019538756716965265456224232504046702480605430207182342698259248228505103289735810384451815361962733013250365759515327696290514079187181447845018051934413496122864916730308937018551775713309819426801998918568591642789523214322937104891865132192759824713600998714123727433928202147452312327864518391360614601021365707860606408967084726303736364207302598482828751287400634077926237027930601433588212712452)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11463628500450274092453440014329132394472578126,275668146175924032565714000,696969406425897053925368457537443566361691,46773449806566117454382389978762281857601324227678,422933242207778015147818319883329435416278722442364705986823986271,3464669120166117500090927854911977053114072058026999527029921122753632,3464669120166117500090927676408006831955062386657603373739696575356001,10004900201858505708746122574797278479049771232750061526115,9612581343396838161006385735846799328043374017471059369060,9735180986666109269675053498018824062732873147245747543141,9539021557435275495805185078543584487229674539606246464614,9833260701281526156609987707756443850484472451065498082408,10004900201858505708746122574836897396600477670422237977705,9710661058012255047941319945624038033345679758962986359914,9833260701281526156609987707796062768035178888737674533995,9637101272050692382740119288320823192531980281098173455469,3464669120166117500090928524059549609062315846819290789403061627690095,4327494373319885465059203739928114778115277417116546387435418604051569,422933242207778015147818341664059698866463874270873978896570784882,3464669120166117500090928523999675865086211297377441506358173324975220,422933242207778015147818341664058806381003266159780545070522342517,1904721992009544800023528422808765044188786184044927989435778155867729463905229943,51627593042941652239723933284186400938234947793819478787398777,422933242207778015147818341672036202864105656325647017651668819066,1185383429933136602531899407445359002942333407699704955,769311085983241382833181807690447614279024830254488701,2297547560477143544840369964682313060027667095955569081097415084959827012079918207,6302196416374713408169425206340870026960588177250060639360,422933242207778015147818319883328867449371772757998046520702966913,422933242207778015147818319869371486676185587195285728858298686594,422933242207778015147818423341797781156466120594375273363095559300,28382569432400834560744889027080507649695088243857868113705130837031263365,3464669120166117500090928122635274252188985902950878551866281953631366,3464669120166117500090928167209539401034956978049045810605416321948811,4165734693316981626291201649389663444031300223833383988571304432540813,340167644704048724891300513352048077740501551628018029877356541910401439014031,232510008790227636721622130912038447532952218470280889105584979794727464311953,290413231359889422170234855731127224622390776252350780996444813224103101209747,340173277405282428121201747030838866813975375280558577734934745348572898434197,422933242207778015147818423347112989367681477250215408511596403869,1434201154225708957750432202334124313561017678010282010667840061311480799864674614425112550558,1279412778944826854577843062610760442366898501965993746639116570849123313037097989480920161440,232510008790227636721671257571216864967534616167991219227144174930864066829473,30830530399284500837718460707806370,85080895838114635157125880259350731940,3464669120166117500090927676538691213779439647546048037536192514497701,3464669120166117500090927854944655460804934908157670031578877842562214,422937259798093937665766880311760005623583990921352104738592627883,77467705229904368014004488578339148558578593602741,2069087617367050563653125951615459514555575,23041896886558697577210145881332922,51627593042941652239723932617544162085411844155392837007744237,422933242207778015147907822339859598075979512499756101780037213448,1279412781555769882643871645487993904322418297928824689330152729214029764305745447435897838860,8607264268588815069923310086036196503589481153318616341773,3464669120166117500090927676538695201787965362992722041824927762291982,208713946784002256839533280177427553552,696970071039894946382862043457019874254097,9710661058012255047941319945693385647202269068567126515001,34805288373654612761776108930768186,3109834742898240070094595464508,3464669120166117500090928791712069402286995142467975373159482086170013,3169280048465509030704834190751,274490611761449387114373332245171969456,10304424798714567733427097402383799,769318393937453834343190247293191331398103996170542521,2786653345415567154309533805379977122099370042829810780342901103824639327772908986,46493628061101403789660606417134357020141578510084677281475189222666968507,3050356800613450082207563685309,10385237517224824534325980889914816,1399409919501740681563930287522973360627150,28383405207202963685472115766041111708701977516584241283807795966326742491,35450833906236501729764997037491116294222067888771972923181358607751749084,25962752021863400093065534578925021,8607264268588815069923310085669733606978949876492437429726,8999583127050482617663046925026294572146584806269794950623,1904721992009544800023528496431408729180783461599071620869339818160514524794068467,270826244899466171747704309,30992789678531565426005931521187318,270826244899602522196090359,3783299521305050683868794789368,3070215825937757376390993583610,24339961177118580614623372737945083,93911739706561598485480682908085810082858883390972,93911739706561598485480682906019774746603413609981,93911739706561598485480682910446993324293705997822,769331549147220685422574182504588029110193622711836159]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 941483635212922268113721381068906259622160499862911053957382944389532336178379744870152206680280727150798512816021372491681757467181451774109838650978383722176167464346000003503346099553592419651530220841573166348057421592344699050160982958040095041982401326330253661658263632013644780637458331174988076200903337964775180751683817036318889196838505923411632531145172107962961464925550453310021920654249201346011909930080038673030635243211140523282003717301551864191091246236285475064364130525624160638781433000903932475999168748939424815583693338645501737447535871842748864134918958185610335326690935328747734698093864410567854368581791788272502367262149817648474442767941747790087348367420862452770135190495617864355668105575899584579167209790113661634165433039285193233361257015058417951054248419353890203969064779871412618509042506579849097877566232066310490898244339154547838053528802184745924481350225797827162826876754789109473416231271239535072926464574875469610165964010456969795059040681112927205062686987182117518519518909310277530756696990340527873836829674596277392176305439103051933832726883537065673572083757204804730751056330349677376557886782870769024086493688834786852001972089329466096631673360767563814041310616172727152017878658196509560323579438928274977696087701804838133580657890060433784664968064801258831765236545223689455603816729639630441669338238313405639205303924859426669456901843637827456035659895191687324411907104139055355572612109941764864230134324752844151096242128245626517151849047684270983471762739382624742794727265334883910835224806811739576140515713636894909593052369341170344547021150147291291898981834363766794026239843038817657097836685929455488441958292644232969313512065402626948753424373163330228456650060574170786162607225849254825805142573537258091860528979412378141325888257345668636864419519644475223928087729343529051511928197312045502596137784526549013594244609935093404196264877608386877032728486832942850802880995924949960650692932821503002549383709433463163678879399580835395581303753330569305596508018736307546822302945052241821908365108916061556365760459325957721912653316289508808628241364674771725329668591306657700086512412248606768388132317353980377081406245662845170979117421913906350795593571277634314757923100060149701053174664768409299229260883763526517553250403184928859281116170120586554983116294600072516695294929581260607942219701103827763300320825658033808604397024182946781519006633132905890081484312512474299700347760533125606135072584467704180766772861435281180566825008433073682907170585948433371895837500851890424124852206206645527761477580441029573142248517274474307078955661994029176700307122188533209132269991770505748264917974494633896176249384417891666992466880755664067355024977656011445554054167705675157899252997211339729917654218745394050182695800837239720599265319636708209391087239726636581086643561817805698677486791174060360515684262229332384304805292998660077185537658440668475686457099875946794379713179937210051523055962024758370632390380736390062802227825943732765720170463077394854665285930387376265874180891914005407500895783846549286009920900731424749312465555519746446930347336)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37487819466751489383936,36750202129710532730369,276876482852898336198139394,372364058581574206751153667,422933242207778015147818456022195581742575108658801084236211461638,3109856504005696967994166812167,3723878399419406489252126825992,51627593042941652239723928631239378583712539176930654788296201,1257864355311836881521593851402,3464669120166117500090928836313538531456919951642658556224790898679307,33831673308485212695278006945750540,6302166484090162361982120087333988869715230897522139766285,33507134947786305012396238086381070,41525058277012015151513885135600447609127853427802560758604965743019466255,85080734004695224972493117330371517968,85079273245348761317871070309357362705,390839825546633571752414781986517983925262634842868468053093081524115174366740,3464669120166117500090927854928319911322247598684351834836067959315990,120974352189418631133318283709503544863,29856974740725743986933940524129825,183030554481360026504182460063472835305179491385682346230134192468060187079305659924225573,3070244840157428127490381028903,11463574053941851849828348227405181458859728431,3464669120166117500090928791733858110190099431536149121226933640928837,2727391323172138595792597701144174278405402996290748682532246500400996152583167562,109625290238385477457649492281969434623558860054094,3026423810778687951048362747279009539269656356799319717671139011426227035514902110912981662576030677946147330040174648916,26043228021892487421968038851878486,696973394109864600422990007352034413649497,5709682288401640689646366534165284651285618266,28382569432400834560744888661348455175840622342477154872068674935143046747,10304583255039596334212659381968481,10142323978210235342823097411903074,13381971624003563297959823989270695592199364199,1257898205234696014747891703400,2080014540567569833150925644613477519564393,25962603507745050016952017342144106,1047131988947579934201333110101921209902337831448206544708989545956407980022901065479382376056,10142274488417794773575698454847104,41524370691412197862707582196294920475771008778044837367922241165763845762,212686865038479993867570992698153213571,46051916294906807707264782041814692217665012333869300908718135614466989711,3464669120166117500090927676484242711190655085688078345010254855675537,33832178438796863478068328027954836,3783299521305122719464814517910,2015941199451990557570245329096288199688158407686187696404151703976388317845659291,51627593042941652239723931290344882637090369093504196873592496,1306805263329078405341265764707418040999614,11463835413398632627622153673826249737954959041,11062389331387168651864741685485250375123771076,2223440623365261179769284534237849087720349719827498914742394726771145061452816073,51629137996012636747021760074439290972062328838910957989961448,2074482283102715582542006633743126518603503,1742366692987879642192898471636953986277120,290413231359889422170234861728033684032598155542484494760106900972939978252062,6302385008911905258670913737898378974204139277966623678314,8118451349897431275180301622360714156254207853,8118451349897999232189779310855177319807754096,51628941767730968098386885116679664437865930333904098416697323,11463938881170438523366158442619725490116927469,6302364036728338943749767989687306413841951040025219833840,28383310901693287771445779280995184078238588699665758365606270914622431231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1827215756346088694238003039904377421319668946457285473401689313215666686603701409166917662781302703816349261899584068675063607283024211831409583847984932873588115085310113788070142641363012837421556073933511492158835744972179349116650132227116365423843919266797293688104015227353903118551201396629540801011869561353031459775381008192780650517156451578677594810069350411099392656950691763012140399290278545279899674618859813940837505597528516667890982128206448947228037875088316589348219405713450735917985798497903192692803262213680395485070551492598263975291635076334467978797535666802231042033883120338578718150481757138962402612534088311675992029350617597906060124690596114815832318824847958431071910397261128373330819603127789078495055976780127793524718224430633322956549172099335525644072295997778908996385052561962613212827088668220864537118074843642146707653202845098258868080913703612218923097794820857264172396520463085137545311862550515742021072425208062638779778010301869800847910505197355886629430759349782431414796151377067634099543139957361093719583080794380447181580623564824686125386739412597332044025431947527455558370436554803682230450183526040680396187654605448303188209424047610272591087789400027365978911246912994598463862108029867812890978285013153366491430170111943059065706192626747710770626762052064584296192259486827765438295697215608335694172406258948047382357088233348061973641851432613903180391693246876339695257494366646999479488087908237976638244852587912106008807403131548361271221815578181043113577710249058209677830828154398641837603996144458040715762857077079448587213164244425051940848757341444377977585936491299890694076107277690097633240707688347358901764422542909472292804684791512523362042641204967506580791104094439303599507169720423150561064801838547881603368351722283204275579845141245011766451613872436313568235956150987167250110085539265071146019096406439861595634297184268887921513484935839354457551365436194500361825863073899745772459804247682156428324168478888617306993496890359235501353512174904004281959202530498366739525825758375129912204745381260592947093366881644088537968566021325489321282793663148420999859719425394212468522132688437805075687036263559426330895726460353101448056248443268868613460775137303412360020796554974859640926559383703561329893187730271739075339675536468782172689307152655489416660062904505646982766968109027036928444114497085139007184526068919648002219021353669416913624156543803620736324045259437658492961475356809316474611005524481123753063889794834665697777178420846619437244012829992274764468195879751671063086173292159489149760119414367834879471106073701671744949593911180170286436150534057543463206075221909842246729363815119435369078610848261065582284117667237298842637439859965714299536672851398035367448777591111579272171501773853431887643889788382021612754720409106294770280852220864814967127797387463381129894398965713166882363183176825889121777614929896688487351889716703927412524864576813867566123693980461848048015501915211842958)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1904721992009544800023528496431418962056401463301743346837072319205361468566183974,28382569432400834560750885933986433707204305937743238829127569664514498632,3060849012729531905072549947007209997242561652353857203161184865245230441255805139,8999583127050482617663046924620212757985347091771439587587,516740058591901638888900047254298403407602070921085576272164462855,232510008790227636721671257571216864929417007031816576574552018612494007050629,422933242207778015147818319883329435416278722590010731566922703335,93912497812106992156216375657032467709311128478184,28382569432400834560750885933986433711857252950194240628313495716804993513,6302166484090162106079144797051820623562105010993199555050,23192937139232302581421870221242215747183326230231381733148879665782413318570268991987,252573928583581989430317104130395316727,11463857194128896077807305502335522647701758456,686227027995985861230861873057703557873739766694854161159169024506,3464669120166117500091660880613578332993156440081791767901707491910139,28382569432400834560750885933941750535078395141212952808389075265473257980,3169280050826692269940902633982,769333376336559461563548520247026545795611794678784511]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 73028997234353911639353991033663783591781898055522749865791213216686309300411012013475719287892489604612216089007011777223203505698274581312504385115050110823460064156123737488790061338851942112735800035759776634096479941542574378577180531746568359030809642897296612002546815384426804354386454097890066697803710996814525286014062267232398077909779496175842921449702952697803271002740409488852765316551596942854064288770568037519112061045262162371167658533795505818788864890289739740094327573108332410302430750457366592448605555831547329735871994058610744986680533587242541443558106571544904165760651779080326625181760603775555809629996475441736995910417930144883634093265276205244880851291574436667320679993933774992088970769086648441796720386446192505055863883137547882034813200138137859176484436184326197595299060873764296818539488602810286783200422621683675426313593956430570412617101273841976680787217212910894037179168624306905523020357570990146538207552471768384500124000381324403839428384829944265348753000190540070712372940839803071824153432460176150192691007146123078727265185229022869865034289081356434120810826597773740842176193711841899244727096300265687632093879778788581936883470091417442344481303769259633310749635572581550074748944286540297667624906930782346593000664473878862071642605549558061384232786769192174507180154080858715922156716392233697634244112276784591315105705696759123100590968146630224545804500525545173823471214347216114100267436717775804891232898158700341721414318398425415102354808277373343789920184919708588693957971599098675465326224817481208857900192449726240404604295965937072561898787760491743236260626387468088915970399211198741764911160385560714926875606803242666163163248176112754181023800385249470952503529438022754293651433630344461398145941877762934594664061242880497114227580169111455280339283992398387489938844509743348069294231102327524820173162863648864787137069150716726944194384873194818167882431973170463086923077255180596613708604067657587715497033542453477775735127941782068408677163424868641162146842477587320475204063238210700302572053156570483469378219879932645809435870460337496192388321724052884320121940542032024485841672702593097869905407677975512926817855283485834112078655064940922906338093552499877374468201993388920651116446973095557419577959916726791089566290138956466437000212110241739426749143129441632585291244666154596453263898975844716022946030611267720434431111527525713239363966194849922845742643242078423793261099520777084728412461901274798012399225860055404951676725705238736666523225721322031088633921651353382322159950428283936119488582694484645476602905126689613380775478159245726594435255992777181072861053962001305070946507644577808115954323775652494502946423224717085571041449256830705367883349354039879778591984662055249514001269991352088784022708814542673622086857972145017)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912765649745045202801243477547455785683693904386,93912765666083918647676226609813834185251807863300,696981369477839309918227466236388059816460,28382569432400834560744889027080507649695088243857868113705137435175068173,84416120086082913803342902408424956431,1399362067131573700036036538077039538479635,3464669120166117500091660880613578333966949785544319593341184646619668,13381035170253353761456693683714755907792577049,3109815400085126236027799708186,46493628061101403789660607149178657024715084392758531341273189740453339677,6302196416374713408170757030544577875651354988521022857776,304676167326363787934245439,6302328133481212749754942176598931708190682261818883482181,3050424504739119251528302043726,1047131988947579934201333110105215634839317889542225532821259557629199785658664738360822342255,696978713618045688164392671673345446290036,3083081092758790229278450197075313815914505659873781090041756966506114943842296441,276876482798848541182435962,1904721992009544800023930942023408557234093511454212902277427800777166341385527947,11329998273769535584764367175291858516746707599,51628868222921015285507542833875753183924266825009273203106449,11463960644618953156487979243313366524734251666,28382569432400834560744889027258913609954024073852634626831052280370733754,33751197367694818747144025395962555,5621571813343116175203220464105059711502030057849227760015569717076786,51629113308450475752528500441252324766593744216914252497101622,3050356800613450082211859145527,51627593042941652239723931289695370153544432594526162044363638,25475914766627096899858909533479799,93912721124451978223608540623909317111489915822969,3763492480381408793662777598843,3070196483124643542324197958524,11463971549605430575937800546146489064681153405,769334107756199011881658006058723967935323322125689806,380881433777776403074800921447955709418647916641191942670431167825149460521966,769311085983241382833263234439307352730445111748404213,310731423892980938812466166,93912587238344255999064235433238068241589037474807,11463971552263886567507632291954103185241842680,11463971533654694626518810071300804341317018617,11463960660569689105906969718159051248098386938,11463938866547470216426317587338490891568718843,1372183342464078175988716078958694672147452,11463971549605430575937800546146489064681153533,11463971552263886567507632291954103185241842686,991021897111188618511457395881948262736895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4144458487612643781322744573356274089839234202375352559661700792869395355529898249731612112633597572076435773406761014970592988150880981702234712806691219552631838035013104497093537794267771047836019431517796790807342167304428154493858398901659430993781246321850158092867389381336464789475891948919242638755416037435658897326904795199368800880800270587492880628600299853427391212306923621212489017340248029429328459011511086159980884710852327700954067446538553145801589627669295518304894431114334700843525611677819200604927777868658602741337846875714683805456119689273071240951419461921822925686883760136673624753028349120475783929569298364850758537414688399462390413188123731344068961859412606164965156497600920529528352003383579970483534157251259577356943291658203978611909754302283698760994447737764654366575488260805748126355750814618886669639329409788773121148388899812060954842235011062946971661182406544988451267071262328951272606579719409476372955304192193166516310925979076530665363941883266467463159687028835682845380135815099196414115832731431988383753851572133402953034286193992480212738959423711056420573655088282165183365658853337875378163065449396289895075670261681894636361675053359603613883293997507862529204863413571846000703038210422872897340819998251233272974703606899405596308809490053223248269553656779209304331409165996213077187211544667768861017674455742192836570844656082456817131803710681954545141637630466985625758479926933580734564334662173348352463878556737651276306855214926762514995651141266049608885578429049056358879217621454232624011268644067750345259182019356143346933182888930210483091702573826080666969288491465066486038223848315903665522505259478366106204622643167177027276479358235135543828638728028594423044094344311495602941910727634488927966706205588490862400976757580104653947547764945906267799993979274221899947386990293060553112320351504694302793430502574529772241037483576771149104267051275862186519864263915973892377808732311329221160406714289000538231543144420062159266769741940143784310935393727755115606380364707688959557652785272144972984067554627727115681310263579014770901381237970863210021165993016653733475845867191763668324911578709103916685463153965033301877320041752351506433201036063647615712512938091700236329529699450386366829710669098479691446612488535556781373275323400058038418912007692764895002950642430172027141479475769389049950761926616854262568331502779594886418585921823746207391459643071690183658337327739960580504478513290667493662653293774195091594875828896874276034200788781358549867594016609875789390124933939236082031210619955160481598980731499111828011416421328844101549676326168971404505106449794182302476090323339306731101044811859601533917321684054179773054438716046216299097429674829863653959237611699584867009395658813569331942880037966855332449884307964863625543572277419723928652371033492454362050080446664470551266403751537715250584236875526228988286844474638445245911176403670638893795175005654221804549126909957078505577069021685011185549949777225168098704501144326)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [285340734711847585269064704,4327494373319885465059203739928117439167447125567280280922596425114628,28382569432400834560744889027259087837849201012344797369720263639227474949,93912854624030168646186640228524830083095224165465,70271838236332644933446212304747779964489131006564469909647484968709507381589290393630761853391086685,769311085983241382833181787873735579156047588800898160,3464669120166117500090928791668512594707107219540668229263529077417077,84416120086082913803270827221932483702,769333008953827143372372294084930556545409135145854073,696965421338087839006106409514704732923002,28382569432400834560744889027258913609954024073852634626831052280102298747,10385831793727151515569405547259006,5709578821958819400768405859999900212759995523,51628966248745313535600868028993655846166686231311063295435909,3723878399419406489255348446342,3464669120166117500091660880526446104746870338289884683851129785459906,93909598649891646946012252053407485728617863095697,769311085983241382833181193597233252066689183636202927,6302310173452788604549153597551842208688347474467558303152,769311085983241382833181748201624997166596862476854710,28382569432400834560744889027259147727545535659074266796537440788944922044,301056327464807408079775166,206055327889384462457910144956625954240,28383378341052065023754210960162937244507869422130373764835730827290912200,51629088887299602399007495991010732834169218757326892852094419,127827432821317120046291053366153422714573048935301273514104421269180223370237149229393401,3050387024349272304690211890682,1254941988854864746261408835113543100630419103547152031665376621035395130277109773227661764091,1399316202355398090747733009007224485291519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41368958889785798705673030068680607147604828760757455971063244164622019801763492708183257140273968796636156856286497674009959672212864292784870567285851433274118891702468245070653043278024289401382945130121288802023148273876349709634058192014382570050254842956193714726417875712448613919436892964412224598489250597332554435191883279207778709993231225469177418029622702886347699470366692169802537256632746782543819368664771422264318699521332977696643826724199523215388905389935678584266429575382231748607715341397367758909492594691172077114761087339440557557952763736879932802465566338366208979728982672431337660687659917793851941847589597669475473020021745599963927282443581511777376620858637465329033370266797700100677802401577569553505115132459389913851071495378843704090257185389589077308318947048818906958331719410979280502694766035178767010579020958690829479673825560097184173529808844133656603142945177914227949393930568766233731248476684629828588228728786661493911653479198818137197102901643763950491565102127557533163039449111284548242882251350984639228169079793673438405799715730525758984432675870092096609977611219274938044732462803825366815314614291637142102819281291445754244900432961816762623053721070829407941552667553145477108788539867658594402608668798036850727957599159069199360390776389093201058700861020145640092303422417605910459159732745666783247606116555843833727312688241013492987236657278737333446913292193954887558085651420184622926448258457335353632610132085990598262255858342349082369682882104869585431305264108759177777617570377747601671797022487171802059483608067517873551832244866919047160632059783013043354599746260525975667691567396794420449293952428077851685165869917710996547789780500727867038184985683058493789229785457757362456183047817824239357770531083841545377026414038553160264187824521881676146522311649225010420216026887725017018215111831791317995848709530983751861934680202262958449722947407103769719478178304236809692340297840529341270568520778384685746567471074719664121728316637376920406928860191171368113814762257476756656016015431000217627692072176143300133851090389159428211987978956571558214866410842160334504840249831743805092483875149265644347081548991159638830721005845563886188179831808207278262389296474450069722088237726535435701035744490597476836276487431730183299897088152438767980135364083797259534707392520944994699898685526418828631090967940315084976061282057222698390062390030122621556819440794976705064798822944249359509310885433777513003345789116238352581716189571506375474403972992382240523919465849016111822343533797758497732162712349731299349845531877076759376943566180228697014322189726641398766028202807979268061888711783938914388909599170350706194382756939639727477539714610366093566122693061789121276827162616966569759334009680020204193011943770513475932536926374899498479451056907697186721198037445674942360507989739218404105012324862335667605185930463387735184550)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93910044675688645365378563671537262215172019496943,769331547452189812469454080451847270653623593816336368,769334105080055141549560936833812718536298263223412721,51629113476070829378064080783629933778883035080155127700826111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20331123623498796561711915643508674628484809548911624984361761003431306485660968982160628580494330347023269339268001921031094585404686566144337725968941167389909022197149726939368661484031339770307842849571515874081302317086396712571096511449220678646343345604507245895100648862492093902500033793640625595272894117027029804499985484796359821455056551369105306999099235634882969083126886100444582232864552882241846492056554297580434243087776765533515098992630741348039544287496889488871383871932907160702238938833708739879471996470657428065586176732519492896532707975991462442063596207529418049780854113795315756926978770708969119200289612161734909413596094110862361115416502776281542280593789345178370810500077832708127818136606986839711253917798698897219591271268487043259512134731623544203779582210729111593536670177397880347716460233561251496959246037834181935016961659509366089565120935976546519078889443921224548990010787164326958497093391733583894819305116982780727592776102565513484101060412692576627595415759057844522408654190983853236462788825895861636662627330980910995670936142862737924446645664072867284657288588707830590047816352072939974158740464621311802948561317112476848825733209322580414620929253880866133894135489184986054418217464332215481628360542808891070258202804060483588273179941928982753137955946512096426197716138266910584431545243013370609086897188048804141460778827228493903169626961839617082753528263575848216447869901967258202604977857550338983393723332505723319262519098408594392548543431693703510569951393243246972386895573176685672016425852393147670563211525062894968920505521505698464808690597087614053730096011727432140937536670218166722411356199668331521761937256630571913875265879685125399811666542845401864408077821482832161072368629286490146295546568773272103080925679554366419204045844766957635537101225421470277838937462707051231134630210321518913379977068691662648099538602070347534944849103486058137914670456586681891261631331249548064710513017828010696093467337271635623613717618528594724971020638308536392373617479780639828182111531795517913341166062443414129032079654574725604357408583565271528503590550677247024946215568585208389146661445208311929409517246767356651688353995504206988848327710428980902478305280964374239623526491484184993626394595632194731899987076843236032497875184340832767616516529398568546081305076314057211197774913541630886524392759899565698731028412062675219668823930073625706446330190861811534999333938332490557644872929278398964147288950246796306350974734467206064128124412478585175369277016489022550755007581081793557767451760866548594681894665026595566638807891159969871415975509704351148490928054153816555931642791895076247098583445830737109765387328678602762845252070069520779663722315351862990663872516017379872716219646121179350781)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1399368713433871349176445062034384638749095]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 424 s12 10240 (Replay.Compact.unpack 424 10240 7067552463644847490837279975597842361472022425799313461527756528012502502603320971586995695169870057842247882312955154919053179063640436308711176285219864208167975618615134626345324335432062598735527256049015983944333218638749944682911746621591990917234060672008792229409894823129654793295100671086386409943110899581532535082970687983668433764089144092491982336968080044454171371260632109843623857399930689407016969197391660562112583121215708336668895430902984378359049899605325973673929006660697957684830903267324815117823629813186975878592665577622784471791364312876509415354239360614990802091617161983194810503540114124028753940971983472768031483172217865504041820088236340718854700956212961180882563335739422456898376999846445774726952656354945070957144783671265559723632803323658195341317612253275818616306061836364501654424832354716193491764130122206297897521203634931830077041254415923136008019681063540113622093745123728066327934784001810959199161294304588904090871867582615018889911058615113554541562282130421215683303480795990140275116198111406116942510109363352504445146311854583457456111909749551512995028323966856477513893404213440850031384463358323416079058821521961864488343854180173675286775461580912603086496795829588718143498692623816690436961269126761263402026664869292509517418484667253812647931034893255888259552048844742693787156065537810902016633110543215428509297173629370929692889251894587476648055337011497288741893710142612611243937821546659230437782130267407006144140627396525245519699913304281281069308738137216534109020689443640693910544758502573206670478435492800719736888733164720742428801964618932733643827061299277808776173467817694101013274578287721125293791256257585312830744115395624790251285387864231557233686506730871978739438586161746234979618376552148523447624007598772105297084160406376043150869604733383533737979768064540576801381544167445908679825245741299826341644864852292516567253790426606452214058011770495316078851836616308427377332582339258992914028026417320064138897786454597584976464822945173076919094358870962836894273024166466336906235799942710249944132012968149430172227032627616655378293749637890180024265853735684918110490506764217711432659547326979190614488541589649781732979621828127086688129420559347362724218773600404421669195596709409544166620115879396372306261671960572160640822280717285527712350713579617055617270367737161837409196383684950)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426758175892339648847325203572305868643616562440105361408 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10663
  rw [show get s13 10663 = 231584178474632390853426758175892339648847325203572305868643616562440105361408 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426758175892339648847325203572305868643616562440105361408 : Nat).testBit i → i=41 ∨ i=45 ∨ i=59 ∨ i=65 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426758175892339648847325203572305868643616562440105361408 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426758175892339648847325203572305868643616562440105361408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426758175892339648847325203572305868643616562440105361408 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=59 ∨ i.val=65 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
