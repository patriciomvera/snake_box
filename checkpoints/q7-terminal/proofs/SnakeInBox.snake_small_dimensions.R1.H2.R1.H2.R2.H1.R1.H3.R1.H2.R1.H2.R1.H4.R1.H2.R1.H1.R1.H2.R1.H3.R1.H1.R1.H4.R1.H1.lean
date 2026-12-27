import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 6346382602072256233604)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 9346855575561) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 88520417992845) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 46731190509587))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832446984211))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307817394327)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 88520954912905)) (.fork (leaf 119307280490633) (leaf 119309428007049))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)))))) (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 18143888236557) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52228882915351)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 105014166282391) (.fork (leaf 122606352326799) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076303)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528357404707)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724199971)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (leaf 127004935774371))) (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707295297670) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 97318121808009)) (.fork (leaf 101716168319113) (leaf 128105521225897))) (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (.fork (leaf 58826892337187) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (.fork (leaf 129205167038635) (leaf 102816082649251)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130304812916909) (leaf 130304812884109)))))) (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049777679))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 105015240155303) (leaf 105015105904807))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (.fork (leaf 1466419) (leaf 63225878470707)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447603)) (.fork (leaf 101716973740181) (leaf 103915996995733))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 31339772796967) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 101716973658265) (.fork (leaf 9150449853405433495704) (leaf 1531963)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)))))) (.fork (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 35738222010417)) (.fork (leaf 70922862534689) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 15503777927)))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 59928820162635) (.fork (leaf 44535388921869) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))))) (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 9150593986187843240136)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489)))) (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307766132933))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 62129454227529) (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768))))) (.fork (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 132507057856721)))))) (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 141303419314385))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))))) (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768189)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 139104127525053)) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 141304358985967) (leaf 141304358985919)) (.fork (leaf 141304358953199) (.fork (leaf 141304358953151) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889525345)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 141304359002353))) (.fork (.fork (leaf 141304359002337) (leaf 141304358904033)) (.fork (leaf 141304224686305) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))) (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (.fork (leaf 3211529) (leaf 3227913))))) (.fork (.fork (.fork (leaf 3260681) (leaf 3293449)) (.fork (leaf 3326217) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3358995) (leaf 3424531)))))) (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3375385) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3359011) (.fork (leaf 3178789) (leaf 3211559)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3522861))))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871)))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3178833))))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3342673) (leaf 3375445))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (.fork (leaf 3277149) (leaf 3211615)))))) (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3539301) (leaf 3178857)))) (.fork (.fork (leaf 3309929) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3211631)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 11275395112) (.fork (leaf 11678048302) (leaf 12214255623)))) (.fork (.fork (leaf 12214919222) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 11275427880) (leaf 11678081070)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 83572547584016))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 123155503644696) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 123155906297886))) (.fork (.fork (leaf 136350046027806) (leaf 139648580960286)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 13892911144) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (leaf 95669054717996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 12214460470) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 136351656640566) (leaf 139650191573046)) (.fork (leaf 125356808634426) (.fork (leaf 136351925076026) (leaf 138550948364346)))))) (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 17046683727))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (leaf 136355548954736)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 3] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 26 0 [27, 24, 18] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 3 (by decide)),(m.bitC 3 4 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 41 0 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151735020720143,46182978195472,81367350284305,151736094461970,81369497767955,327691245096980,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,59379265671197,59379802542110,332092513292319,340888606314528,464033908625442,340889143185443,464034445496356,464035519238181,85771840229414,94567933251623,94568470122536,367281180872745,376077273894954,376077810765867,393669996810284,499223113076781,393671070552110,499224186818607,27651706928,57720213554,62015180851,53959954484,62015639605,62013018166,178140481753144,195732667797561,230917039886394,195734815412283,230919187501116,178140479787069,230921334984766,195732665831487,230917037920320,459649822396481,477242008440898,512426380529731,442056560644164,477244156055621,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,398961164933269543421546572,58794086477,63089053774,55033827407,63089512528,63086891089,34536232497912903700563,204530908565588,239715280654421,178141553659990,169343313154135,239718501879896,204529832726617,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,32174977212080062009453,208931102888046,195736424386671,208930563919984,477245766996081,490440443531378,543217001664627,477245765030004,490439906529397,472846644777078,490439904563319,543216462696568,208932176760953,204533591281786,208931637792891,490441517404284,486042933760125,486042931925118,490440978436223,34536448719079703908480,244119770468481,230925091967106,244119233466499,244119231500420,525629111111813,512434432610438,525628574109831,543222907768968,525628572143753,543220758188170,239722258862219,244120305373324,525630184984717,521231599505550,525629647851663,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26577834143,26576785568,22281818273,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274909317206194,274909316681907,257312835670196,556418657849525,556418657325238,556418656276663,538822176313528,538822175264953,538817880297658,279307900653755,279307900129468,279307899080893,261711418069182,261707123101887,560817241297088,560817240772801,279309511921858,274910928015555,274910927491268,274910926442693,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,560818852565195,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,379611858025047785011482837,25962752060549764190518612958613719,25962752060549764298613802255945945,25962752060549764190503218990452955,374793864665728548109258975,2416744297419774144179768430816,295012731564574974149791970,2525699939344351588941450088682,25962752021863400147132925538177259,25962752079892577304352679485509869,295005647204103767823323376,25962752021863695240977312612389110,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,6174249214,10469216511,36780085505,38390698243,40538181893,44833149191,3490025737,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,129757137703192,120959970414873,120959969890586,129756063437083,129756062912796,411265941475613,398071264547102,398071264022815,411265404080416,411265403556129,391706724319651455163306274,33650680691584670011683,31289353326164871090468,33650536567599693697317,33650680691583862575398,394124871286943072905269543,33945864629959086248232,191337842970921,200133935993130,186939257491755,472847183614252,481643276636461,468448598135086,481643813507375,472846644646192,481642737668401,235322603573554,222127925072179,508035851194676,516831944216885,503637265715510,508035312226615,516831405248824,2525699939344351588937154498873,2357267556681259372349974155578,2525699946428766109927489311036,110874169661,86178107710,26714110299565811962176,2476177510334501902959958921538,37635807919851809476932,379619974628471217820340550,257527913381994995692802376,2079954478262363281442927645001,2079965361398734984301899256138,3109892780192054758674024436043,299850058066420193263620428,111947911502,102821105999,3793195778471064201276532003152,110876397905,114094936402,29856974723800339790458176694391123,3783414369405650210799482769748,473913975381508598435877205,2476177510334555939557612818774,494455678061052546466845016,2525699944067294602927847313753,2297839181240535331792960917850,23041778044314926414897535674814812,2367220645020199975997378335069,295012731600610359648588127,273243506387217992029409632,2060145022143449308805405741409,2476152119350389026202514690402,2476152119350389026210031047011,2139382855178826834701491671396,2476177510334592010144664064357,2436553755900015486631912182118,116241895783,116243075436,2416744296976998214624686018926,2060145021258005580073207730543,5709682305685905030576451060872606052309700976,461828554846805749273661810,295010370147117758516138356,20852832866560408377498278493196661,278084965896596592349352311,19797493857452180284986300823703932,2228553225847193157073919119742,31288614639056880046464,3268312835528038054057002471810,291386101679666085457367428,116242747782,2416750342639168027681126224263,102284235144,110874038665,1709784646780773366659653855012440492937611,102284431756,3773395991840173693419877044621,696981374102783336584288512231770890441102,113021522319,110337495440,696979375635865440794415236090395668844946,1862087914042038434918423728532,478750269027835068952154517,484784271504135513069195671,102285480345,3819501137640591771,696981373615926277934134157719443315626396,2198811231504886504404969623966,162185370026511246986551563982979010975,113022505376,27747218134252147839394,470287788290532664729211300,1938474340153056681989179226570437772317095,470277161668759962972721576,67797605706495997883648211980384342444,3070244840157428127491185906093,102283776430,680645826161727554313344698854611398824368,102823268785,111948763570,102286004660,37192671763905632932278,111950074295,3793203041324257920268678074809,2525686644997600917302305558970,3783299521305122734857978089915,3525801946881099906468214346172,4060590826956706340654743359933,284130628156466261864092094,114095002047,284125610047548079492993473,295012731672674566863458754,2357267556681259363553881133507,1881880445346907620353327534532,1733320387077744279796490441158,34536232493505190302152,297430878405763610013012425,1733320387077744297390018793930,696981374102783336584288512231770889916876,696981373615767788967665741560503438676429,302266581756288516842918350,37488324078818037895635,304685908918637764114682325,555392668548685884668290331002590109766103,25962752060549764298607202233389529,24339961175909654795021939850645979,25475914766626949163754738743677405,25151356598886822673028004585443806,23041728504950476403144989771960800,29856974740725743986936144111047138,3793203039553154298817187156451,30830530399284500837764638853992932,25151356598886822673028006196384229,308312391481982579375968742,86177976807,70456386216624323759461067773664432619,23041728506159402222755218484400620,111946928621,86177124846,115170382319,461828554846790351815905777,116242420211,479948568225676996370371061,4288379048182891887777912721910,70452816175774495827795735522111001081,479958604479581744309408251,400169500385016218778800636,70457359891139638563532955323616924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2572751732650646310850579383931640886861760733652440719736248227949046900193099808142214915234945667194062501518224583118874193302818906380374443973357542057911292897895032846670796702001217916044418288721695657651420129881304314787042270946839290315274712997242670468522696684886109731446646275941581551711135867317671546454928421997270988022588455162254166276119302517058709121170050637194470986771171560437697875401031339764443553562076876363095076947663980996890212815001146609402697557907952060391132976912676023470606732194083534067247098778291215850620022792949154998199963271519721483409156877716879085034092924678897370439579872664782956890071361359620456084506817128480613559957819203649127267301217447149549945623542007991858032453622979982458173660172238102716970362898140079419669928721377729881868044347896882064805850460560944186304044102484983757452629437664652001627412036574804223403158186686939088221922233211998612268467011739090720874720142115774838174687435827308695729001676560883493902484824024852746303178887237375398503935195070393415980726917984041569444626104772514064629793574185216039227146442405973764004490055245717306563540060961690700734970812076821092802751268594034599896077239679839367853614271560248551924322138579619994456243680539199660160155002488811050306248469125924148240806708146597864070716522069712501587012078211160595191060071291705290415883615907981364286869121200330475472331632567733210334415634381281259304701312981253510233904311463473138472403444550352959514739481396944511228029675940492940244517015167068737334206545020284767258159173257082928715473646077334713467675319313058127455035483478468500126933961971864323920485431990037465127190969535376935067699738084509107677075506308369446136910484389933175919379191589151420033943147873034513493652309340591681067095264620805209291338692060146432166632652353372014581879387457224295378727790791607064408272159019902915148081222596567178889806037121105184841984842480037389124027344854694188044550305835872183365323874498667645733200107385005580404238342057613731787001503550735758393434366822858739156854543038277986943513976029883373154029477588924274645660262981241075473180021508728209605049821433123902586642870040665123225194605960431451915942709315642399851942315580043690898736697343969978058589706679590926347395567851475142786532445279335880388391771766975789364734234858893686669718559930380696095408900759925087761903074383578365369562468030020569433982022420619051834235569490494675543161614394360173951575056739305743328836997204016542056355705891863409397573663160942622199602864775607398265918912326347070808420617708765944054535910255978601749528597022084919692368666345052669778890565500291686533753345386485423448820543107750316224449445793592666340077630700982902581100482216359017874192863228050435035529450048256960499569966314059551053016788948247244426369808592145300886889377774343971407142205047491807291540440102569620448447109986253563403178197634120136854299602837037633111539576107115242378618830954297992076570319715522963596563229617827023617465043430433724546211814097711781435542836588581989373460638679242950575645143307918743634050644605862293505257957791266556379076980603421432830399964843904258083700457788614700704694154224633644133655940955925722640719655172009589232766147415872390116149637173798852314446128842266958407679840760713367799367323043494588610517250524216049716969137750939476353766658663632655195031938690241669240056382881497102964571118969044845803759570612439717727935760224778684755776285815891939803884447722454848664649315405891030029896713663035419788114834867994911731124289254683646473256187683956361370290150815329328502127990199121823111490455836164567501189307406986232940020654132362573800607471767419731940733252130937304966442743092759687417317145750059252097366501957203142990100647755392039163917599832294823944249041691627511616517175601171297451497019587499978365251822628445467530926877162651732351238468880145654011551846595908476952348477552539524977381129824966772489192292833006069761416336799341864411968299988446488325685082232295950004564309036234921365084340850362075786682913202162406486517899465621632738753232818160802318733774781638541758205859335195313846081060511891017599735062116863190891455184689218047834114137182520757026060140044632274935053043340639549825751598466962161062202926860801836984798803348422658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [110873776640,115168023041,29856974723800339231959038557590020,696982703006230821012279327862065770959365,25475914766627096899847914417197574,305895130246575282252059145,2416735828444972180940004954634,114097164811,115168154124,37635771961429442105870,2545513032866859723422497837584,195868859424670205243167249,227305210955793596409877010,27585315141253940271372237661835796,276871759909884336914338326,116242879000,25475914766626949163759140548284953,30830530399284500837764638585557530,28558900523671824005096054492926491,3763492480676610742045980365340,3080101211478870072072065389085,3783299521305122776637540635170,3783299521305122741453168022051,102283252260,25475914764209097614608468057952808,2416744296976998106867177787945,85080734083956028483959120700346536491,3367345621852282965716307153452,3169340499331282292443806962222,25962752060549764298615999131324975,253892933046530587658666959617190629936,102821302833,696979375635865440794415236090395400507955,2080014525801965732134944946546010033033781,30911659965154702896478035426972217,3763492480381408725488492253754,31289353326164871647803,3109780340941191465814249509436,25962752021863695313034906650448445,22717170333585490824875045145940542,22717170344465971189690463112794687,3763492480381300654490599133760,3763492480381300654491941311041,25962752096817538850997489246409283,111947452996,3179160593728676871368181158470,162184964378319173067663356096038965831,3763492480381408776077034000968,374776154674522877107835466,127895220370994013727906730510039206600894300590670,257527470516024240295744079,114094019152,113020539473,86176993874,110873252435,3793203032468739777818263032404,302259497341767517918794325,109799772758,94230516311,2080014525801965717620751525415156205392474,305892030166741407243735643,461828554846790343225610844,2416716485041508486718147039837,29856974723799011120428926998319711,37339633152170875228769,24583548243775866126092999677252200,20122260008790461174800590100402793,25151356598887265412911167240442474,20852832872608580061195873502106219,4080405121582948001594859328108,19148902413385763214680613261283949,116241764974,295005647150034184015811183,3179183563614613658072440443505,23041728506159402222755220095013490,3080149569840360739476367479411,25962752021863695313052503131984500,96915919478,3070273863969513885511768937080,305893801864919384413311610,3819512132756869755,34831632655246777520765,1350402617231250024124618246195105677185665,25475944477188039748974511996179074,696981373615926283982748220930853237166724,276877368242553078756577928,5542036717352771138978317059520384265530819623891921310355,3624823851101936661010415194772,18824344290380910050531342291866263,285340734711801393967174297,696981374102783355927101626065837685215899,374784271350003903954096797,30830530401702795198825277953577630,3466348180898822679940456747680,3783299521305122770042350178977,70456386216624325530816945786311742117,32470161148251430589095,696973397761173752458366480077895551161002,30992789678531565876407674893996715,29856974723800339718409370964759215,379620269776376397172642480,37192743583977506771636,37192743713720954688183,26043881735241000870702729293337278,11330128950169420149906244120977724748571054785,164841148185308651430645697692759462596,5709682307680071592390374242083761383137514181,2476169046524950453928337248975,299840317122515023128957648,166172891318783489594643439000368779988,36601258895891119215318,302267467254038449236808408,295011108088938300936131289,127895220419994674564521869248765150071068923040474,2545476756236518946122540258016,3410841386536655962754816402669335456323151126060736119142460118962932,27941612638507482104269620091430724474293900861340630073807419527255724794,36601258895891119215356,26861378024972473799422,20284846164662158320711406885868289,8444842392710713487595644271837266656037692125169971702154521726422374326194714558013518933201746,28383418787565333967641017882008360168292921980844534167402220950303708055,49820964870353066694346190982953553396280095881117289916896188,28383378339416203492478170164180593471166708958131825017068005478651302882,27389419010871706193573228859277290712814068529635742022808431594086306814,14318428781517191800295366883345546276670182399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 272128062953414627122375195533326173146833153901412484240368734256785251899377289899443731380684732252392772898628457678942043104637883933682294621578519168810587740231543885331721844165728412844251022934933699668850248613510168131860289971684587917598770995599204354575307046303017197380908106008955845552141941878624882996189917926054021047347125073736322441507980407202737914758705266997476691710734897948070559040976367813474346888509918859881113797475373061863724558367634870949103997420954826135425863843887395827490702262713413930645440413305223528056346843013859455669403881936025433528210672720224935892419284531418172604329121726398314951282522176277791005188370226472166838588978543192556618351095137038181869053260051844765344305356100296848677156437231685316521364445646793392888661089899976691624937009032772697667301757433042512728716964259162022151681503733892458651476183476127756126959329588656455390039806427327370282149080962478598081910185050766992926246562504646384879995613022358162111872332691144683749455959352129707282666793527083648237538649136936429232943411910768241828153689146610802867737192115225499621321059351293582885049926567280032480225157498698985462294347739398377294923885336056240599357930030951204467439494744724207565126606480750634942709454070409652991310734736354144930814171610860301753086435068192766591266710991789736449074957166557301955452503282364584656979724222535780637339501622417882428481540559420069302692120109015130549837682112701107526917117624044099017282177575710142408204566005809959134353438024181652928233642566747273055538252884229677489622967833161343738308267294486153676109982692632898695878415889572678892479039752327072962718688591928796318298129832903281821720333466892880315905310327532973727052377876225649140189738008604327754386831446746180452060986100361194485869151258211431040737469094044669645521631493734069500682231962117311363920486732366022627459154236209724618122931084247142118889494628208438985434450421831429257918662494072627517360698992751484140295280869754550742497430502191914036703376406802329256010205007029863679536660128895651040304182797312099437517006328281954836207367332479170304645647918473424451679980141130491274575629859316489114452887295418755494510736670712055600330526968964493182561315431891909815709900335727203269034353090966653923043986486071617070387030900201304653850520218005249064550646402856818809282458578185539527142678255982615769753950163821979151192480507360684033589413000441118201315789926149426797026311087141550473955162389893816964939729969089731970844325920687119011422742997852451647347452862138570503115396917455956361079805832929563089469888194971443434632715740445515628361416992705889651304666230597789126320292512241175651624266311554458690474703919119485991951827440216266444950563247311370765797426496486061662643426187962137302481342229844354608233590217235280270772582978199245610024768799521190528474954446067921485687107193746864722552072390897444840633639363660693478945599099801473628563786372468223275550314287624213003832271007423899895276916604850244870592124689702174766275365446155287221044607278041025652439653294178809886264320565789545422969613348912418247750076162433240795545231819118)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696982702356688631741398027796764844823588,11285538356791257764309948971861605870817874985,166172485690399667443894345174160053292,696981373615926245292694270235690526577709,20284846158615905638880020959695920,220050178208687569570337841,20122527447360128641001240997893278,257528946796050265823351982,3793203041324257920268679124144,23909772878986988360881,32321614270791040505011,696981373615698460698393135481845781009634,37191986873674107360484,3763492480381300700669818606833,51628966329560508073455914330410921892000638160742540601365873,24339961183164980600127593654916466,696970071039894946381681397786508253992312,696982703574187872805471228394173193688446,422945697596112916220547207598443886685349125417405960499357455797,4716004358291584908461681870044202992339165871889343118343824543399509382943799641441218266473868244183815652,316485695122345232894328029939848399815646981939982658310982403506101092104349058634912060714491499875693800138020351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 538105315464807519481144723712179356604812304448200167723807765923365010381623452953700506267767237433466902165542088115851145334193220951934110934316324470277627187562083849584283208817131498043720922582562057422074328818187552143559402599421774786074518817789443354378430025524943881948936426009260113539141150655756282332536626714270800204870729742263432516618590081173846120934599669985214480491718168516314333568761460711288325159254127202438449272945627151114626590062023050017934177417717938527050800407731106571484481531384267270087403670157502575080546106596079833202396706442019409573326498067509831986573029415810849857437721354885316013717419522988385502804231496299538246918351208698423746448526653785490649689180918241125153906428178856884252341247304259656756875218146454988893658385041518375531903989406232527051576671981641307765247424347652347294835933995428987297321049492071271622040785162362961087573332662715977738806818647155913614242104672770250873899849548805635438435455256679402461122773260886388593087205460078879146921603174729880932880654337500391653698496911379683541310291422314138142246882197164593643869241918190792204690958377415746979615798459480621372827199132834810425731163953157376573236388570100910324628763359905791455050577282206614380207488019023933823351533485671999405487854433278566669543934520486201148484389536681150465508206776249923507302761643970959922295332646827342335656928438848240288817120580052089634238433213906179681458449039080961979673174542021141884010464162193840413312473648167853747120049669402803061745130247353309934700755432858246647149838517954578703473788978794341595286081652002039784014271782700230546589535360918387084609139646446263928663367864419118702508652793446178723512446201730066639568484096542968757468653663897244251478019181969922873668693624345402308918747409173453899597806304497558969375154142471580991969738436766614379820961601540467465118804498959359194867364364395306041513760115278548640972312320498508221701053320133711145301005554696024360674326239612235713337837391033714273683990457634330845364778157442686206440855613189826993029788980825758726462629533896055496411395026515927391527293156137078658928518891999919335093465210557677247490209978724855098797204107857337891275005102972388175943131046474379188719688805112681148426435550069493008273845044502624097578508820814439922805720878573740403657797550621919380674183566439293220753618272850162141047706537735889848991326699484827641615435842695563871931151582415962348712105661171034549352262779620994968373009992188979598433211500490209445745458616130165878652110397489087089950936009397119170827530454683393483130374634249138296989312613978547608980507812513624362373341889789184163028038361721926780415225032694099090832215242782769686793978652452206941743190796386443172642481841906748504650539361948225978267271360656884946781760971080345)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752079892577412450068075025955,3109852876342722328979213030949,6302364053901429208185536417286489486407435073146615404070,34240472037204135482920,3793203037191682791817545258539,3763492480676610709047746139692,470287197922664710911759918,459410703171527897864082992,25962752021863695313052498836493875,85080896402675740690495679971961869877,680637185043761743939122031412482794526262,2416724951802412891149093475897,374785156793719442012575291,2515794008853211724029638743613,2456363210985533444783406323262,2515794008853211724014606358079,2515794008705547690636289513024,2456363215413292520407733900865,308312686791968951767930434,299847549129044782556649027,2456363213199232814432225334852,2515794006491740217029997368901,2456343868172419610716611024454,2456351122908090945438878537287,2456364423453307997377504482890,3763492480381408751883483223628,30108185147923100735053,32173968282603196323406,32174472685761461818959,34535655966782998517328,33945288098829181195857,34535439789602838222418,27451890065298370401875,34535655962384952006228,31584104809011551475285,30107896891158669956694,30108185147923906336343,31584104822205691008600,33945288085635041662553,31436639013189729228378,285340291935891636538873436,406215605132538870822868573,360275537912893099765470814,340930363831959589640279647,442485446296811935570007648,442483380261475680100226657,336094069753274360757032546,319167042423477278177629795,319167042423459685991585380,355439244338615427194230373,423142632894712303955416678,423138205676134613663028839,285340291935918021595534952,308303831273901293110204009,272040779628476411782600298,253902021312832249476519531,406215605402765844656952940,406213243949297436000261741,20122537355722787733022400690525817,2773092083064675681564833224314,3109856503562975099229216085627,236630168396478300677392952305434891900,67796956609947007405797159546214553213,10385831787687244639828752843970180,493256788495342665231177349,493257378863210619048629894,4278468280955347790035913348743,4090253029095270880087980480137,4090272371908672979719595071115,4090301394983969988251246466701,4209143638755366494641562392207,113023030928,4169481191609535217681524430482,105504937619,475112864947218479671547541,475123491568991181428037271,106577565336,106578024089,106578548378,106579531419,107651307164,107654649501,484794307758040261008234143,484794898125908214825686689,108725048994,108727867043,109799380644,109799249573,109798790822,109798987431,299848139496921537030395560,299848139496921534882911913,299848139496921531124815530,299848139496921539177879211,299848139496921533272299180,299848139496921533809170093,299848139496921541325362862,299848139496921531661686447,2456355958758781273134396282544,36602556090932803671729,30255578934535570724530,34682797512225863112371,4863988760683452086,4863953572553266873,4863988756925355708,36601475095064464856767,36601186833901987567298,36601475064278139279045,32470161148247404025543,20284865968075861980141896930694859,423138205676125801732085452,2505892906980683546669371758285,2505892906980683557664488036046,295011403236843491831715535,19797969280834683930489893802907345,2416677798529620899475105158867,295012731564541987458782932,19797969280834683930549271726266069,424337980523404054333888214,35420883269812655396568,37487135036140255418082,897986070980790432665326748704344868022670013302511352,424348016056649290152482554,757359659287796969490769460314379757981303764380555008,50825546374240239631453679007973600413765704626619415866906376,20528027078161834563482740957779721,2228560484715782065343349692170,51629088956155696376698243330950661798724788075534331374475033,24795342688717003560731,2545499732174068760676978530078,170825595388028443832807280296320997152,20852704107499319129676703869441825,305893801810869576514279202,291385954105665107338073891,443690829170483356947781413,299847549129044791415019302,2228556856904981247975163074344,18824175905145320743450195210147625,1372168059425439263785085777843312902674218,167500983806671164854429396569808574252,295012731618624756815861549,2416750342639167902335458449198,15603949496482151313089424951461599614876662593246592224504750414670746231720352945986,35569448322215824234308,32764840560311006369606,285340734711818994744170311,93181881102846942685750908770197002773934542427978,763345969994522154481671504065366806963064282153752399,2545510616048292141708488120175,302264663006639271734515570,1399409260405231716858149073164706596525942,11285538364768248510087375825872224379685574521,2060145022143449308805405611898,2476152119350389026202514462587,1904778086644096694927932987630760880544431490622610616033261428764744597450266510,2476148492572930182314990344079,748379461629914165476283668182826538759774975196665751,748379461629914165476445996802434200581922820001109922,3819512132756707236,20122468027452186943345044466964389,2416735833167861145145346496422,769334107801116328184370727826028718818200016761132969,2525695107773648276458404779946,763345239154424281661693725914047674535341554434578348,1388516901350343693203635847363836486883245,93181881102846943253688103951340740177885570799534,6253330186194456456267532154431545613453394051236621981618,93181791888967807820030972401617147770426630084536,419653885012439408695937183711640890138343901131515430330970150842,51227280885307545006828269496049606299149701281757752077326275,2416739461273719756116578146244,7847095608735405066651265562706317807238261199680467900357,4576066273292425159,2476144861072528324441068771273,1312287004127529658985087727291440072628171,37488252071820866033613,2456355956692439659128314140622,3773392364619938926575146670032,20447046011897116604632826269276114,15482510455922811626211790320491278374748479593658311688764110401925685872884962826196,1388518230497150411328427643239079991023574,6253330184733356259576115373071088782925647989028115617757,34240327906621554661343,3179136414621700494063995328480,1742414542274605278140960888175974121740260,388083340809480362934343654,25680461966938727684072,28162495496371836394492901005959524593122883847954838924027299792483162106,2228560484715800079741590738939,504140958497269177328211964,1350395970279875663268720845413545041205246,2456364415188446076417661999103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9507004634774828143178801293501389937161844187880716446874285127094006525566017792593988940368463608151826625966594376992678337508011990857727140137816313476725942915593638741165344386391391496008010078173496445285136461933964594684206898888031963106770545319603393850351220345786428716249357555513951936833297608553938356753339891113470579309014166770653392555031892699606167232207833181938997132849436991832550492335844629705529320028408343232383706083397112424616013698424187366157157316754752577460975039629004891883322543853076543851908590317060247501836797993798760324242024317564404827119240790631649414093594449491590240277013986751951235662640252229564027564147304644525363357255369820983796817471129127596605652003039832303330543591999652814974300476749747363345575281828759420008145658392871433954940397134494080742656945969983081915306222980671602609513142901267753902353365161743974941582361839366051644757757870826528414643826591843689663254600190807380552193126294644012506301976220202621473705244276738255675877555421771942823223499848042489485219522512094454833166285949448243285196552761303479373236728756114830055830747977084021680958864877633099057933596228731607295193988587887063393075968062176523320765463215581756850384867388404529407517684371130264332360193828197153569953194590334356085019741861230668603598551196968613510289544730062694537945690128321462631834789150674478122212276204458273675411364930415986536062187510790711702096404678837713806862507128711286423563427142936728678058022822275305808509664333458527599114883332675735259450929656530788561486346979775481670142613719796460799014405494547429251834561571874065888851138649224185923815936498363966612581847214661480994152991002830985361022956289035377834820518655310537700256404132093725937678442338034197163550082048494733605170020422262595853069583034297874440444273565213005991793091629953292370664556343580218879383182967115267236565158972832996352240855734604936174759448861952824994776955250666634774329235993075785645002133534475272793919646487982184043185538400738480054809237902612663631229324906678812950089759818373159257484067168936822574004913599643874058930292423086035576232506264948996562273790734763046881467442145637850473020405172936095760858398874144089339784818209786147524602681715635953653400376703072826503777328851884267237363599251521319793286217715373360420772301917187747852398094619165089802073910935844707677837576206430601043717121952667368272462143517840324756356200471634890320939927140486532736337215379232043853548461711371824643005470509142899006739140682462077938545899237120656791039565038102137876027171812177731087987864026026100298879870476664109612373264794136635014180956757102669300165371117214227886173153833136293034479733337685197938352884826259321874812440413477134418519583146580930338979643662949980522157227230408106625688995346955039653091296569734643895568632038904879414096352995930153017285945270533987995165810494813166381078807670030096295273475745063174393198289354875315802134903731746593968584009581093261549569713527785649740854158304015456260504460430666223781828603287543461176614149209036488858310772524416506191676636496041324916997599745649564397266200404545401389879603401003041128010553872235799548077860036359764081691591628626020731211546142039605413303937675634088308798302642502459605595199097475114149522763123634076582312584841261038428133245820119318399120080191678840057362918949188511274631580978165348048106950141)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28383351379470339859930309932158778067776466245065310247658914841620125726,6179764408806931542133469959495742731069973088601332520991,1372158087943543849753571740233989697935392,2525699944067294602927847086113,28383418785920231341005271962271159528717141177527654353635676044280993837,419653885012463357227587955685680221057685911570123279865971742775,37192960029468036307001,28162522459611521626596518491089704822943244538285602311043379529200179263,13827725268220773033634949589056312188731988033,167502525477800362327216208234809530436,27451007124446385707077,164843258011563671911609663380092885063,769331549860931660680081313265462147971342548323801165,302267467019820483630143569,302267467019816075650635859,32174472685761461917780,1377629194593401295419422526826369738512472,93181791888967807820011153268926480433935575423066,3070244848421623515705372252261,85080896313483610685307660605618067559,2416739461273719753907621894250,27156778182317086840940,268409573888093161519683694,2545499734240176183113789085810,156867484131134304890619481833165166707,168165922095306089810301841845548095604,2060145022143431263619228375157,170826325673616417293019283142454974583,2416735833905766943472515979384,769331549771783127722391817400906760416835104893835391,6204284335633730104329038341636323841848647716457263405184,763347066120668457638460785753280405431151786507114625,164843420389682744896333561140044634243,1049896470536797712518548265095,2476164203885642158507327035528,10884048715315380472135648763509807713941067918,757358928358746592946120432942397334331902813450016915,3437809562535624639507069345310773334915343167096473278479524205172911,2525624985795799388758018594994,162184639830051325739460439622682810547,2129510768264001333967905724599,156867808570451336551385125321852721336,232516635356504121430590284903810354519829714860350399466009445164504267364544,763345239065259418475571424665103739404239836442007761,308313129531849915131238611,1290502946899312718516175554277818698471637,20852545624570838569360219066079446,1889954889418051364915129613780396281213343931805766454453636644184629938281519321,169496692059368126611771817676410460378,1388516901350343684738792899999282400860381,308312391481982578569746654,6302352082012417501378498776351706909984614347072476420322,28383351379470339859930309932158778067776466245065310247658912642596870371,232516966694258535145515187914925338859250821499911729086906945708128116414692,1388492970459206327470186250015796738791655,157532098287502432439799499471415548136,32764300128355721910506,3464772800211889921718571665825413864450631182981022415957845734070519,28383418779337007662964023962051897371682206874746537248896051073754339585,1350402616906642335155994947139934762047746,419651474311112922814629578424039493194522549821893638751512566037,51227231833477615885326481203388192581630835622013622160202009,408132540528233843849296685717311368009889623222518723378348300579,1889953080166710951742910421754375254597208190808716131913001345080309312887986476,763345969994522159134294106937701706181923640383904047,422945295861607854593049988738657059886007918196350618721840798034,2337456890013122228009368131924,3343421772007291648813438226448655762458112384218032102693502336112982,264782796933714012697237848,166172485977601756558102564550025910619,42187706893368710402298951987489688468857571683356584783366991654401743213,308303831273901288814614896,20852704107498876407818934840203633,232516856266313694683739284904981183952149920599890408912786338266598534322559,1388516901350343684732299555947373125179779,15603897613483216437328806522888788745206309726664384873642211670526426136714253474209,38633379233600253591044403227525438934811163160464138294454876139391090495058185599709136660984985903430858578431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9684074420137435574741186606594155038281117064196082782316724448586948629517448520940255649821850390343840528939535678335375107656249415366788385088737209546159667418554812969873343658565757283616996615687247695892312725649886330656158812688860070523348269187797663356959036704867074875594836982860283839814368367485383028454704556693587482242816529966623263701834133733239625926945887884710305391985374131603780318472528078599261718525163784388961744611876086203030775190203424757289705352788284127440765454483639081020229503924064877164400530805057432777595959673662495828647310492630629906674822947182926802344257412281786279823171870525119520229899772239693943790997589666922311402581317251519339058305584285993648999433054515228584235853139213094532709690950729620098831112524139182754836442191032304130017829375140133678458071946870588376004948640904578735784458711511223819909371212272177960444908103886368753253509584373699418688969495883896267956980761448703589672174858192979381108303026669948009388384817980877416188550844163541550041908952729839103020191900366919421680033755678007916319240696429828552604125815706820526382149514099897343360146186717823426149599432592596195518972381845506652654683237351384451218661169045634981198090801793720194701303316063610677865136565477912758781679548017448393640499675018640486253372126704190997975064016987346639578594326681031880346066211169468834440326981414120333840784290134619311169839546376093320504737532289856801167116834505264261371321134106416195919260681050135020048540813686499068787455075798334844702778922875577753799991880240187638698655393626696547494247961690472019552964748113203294810058688262722450118595787759268277775542780466339984020586048556655298253306859130577645694345133390236181931131649635406132820487763493856163564572988697164986625240081566407992303873504343235686029639307192820342042618493836670471433669904117902118066687617642306301207242811834241739518182659480443050081198430702096416919360938379913666069291617792018587897609438533003843318571752659531654193272219083673357972394370333746993791631019939830129016096381237856203243215196613857272586092887836320029333654265463500565834598960486050949452896453076831017618425287529717722495073391328078774658262611250297507463350037919927613950199740365559294132567229245209288755108606683158004785194909230235172689545409505600336361927925289908066789595408804377711997174913331274510183870983413747165857348565608815839932457320940847366683618280748214840953411104513724051056589620199874068306185067238594548160717659258156870170841217740208899909469727558145639980463487335279500056482145946828981228065367643172863823494046550099782792449722941382163976983313435027700911211686609899668635892243498534850624465429104075155109949722034853024982352744261493658312381725170387541602840954875555260393088804237337093106339219302786926481939607595105400637140912464947554111641262158113126537742726283930053441574884329191541076022607043486832790484222962259983294062004680)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2238410805652363463629657446930,763345969994440480066415438254632409911854919315102233,224372463767446961393697419915627982336279639841260716733588154710506152434204,28162468529843150940987532794428406711808722365851633660467120006347102750,127827554267769279710714609344059590620512093928436171304752652338244125719539274621033016,15603949495577304652186841960944777238457556597812448955571210370716229469354857372258,51227329925165583466074065535254104375241990486301665870486122,164839525652011053487786950749350304369,127827554267771089845640339277685065488739861020722358321938397869135701895880328674187901,422944492147374462647927992078502556699806942356983410205683260355,769333742291891632573503385183275538525397025570954184,10480949485119846711248756192158583070657769601573412228518122383912947885107952683799830230113230,28383324403067019903657349320701969152675772788668260922131405600770137076,28383405307592000490406825130787046132609143443235732547393423904889117690,295012731564508993519983611,1350397299426662575557973170207864274033663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 169521869870372931227326387547138279648647809218666148662500491891311358551180517128971193263839312410437559072538110202932494057831822703007814903155492487182577499128007964832845492558313505773892669308270317546843303461568164783148486012890192254537251545584352600312468065891737189259958188435803935946509510271836141867699250755735108337998632943193602117633011798548674038208536282250076581211998157712901880593727233446478990393219129363662776677305251893257731331562859531870885649582107293181711478514591949222938665374540892073217658564725117315984439666248470537935776990241793218379203271855820191399878752283637771245491908249657030338942454290285504354725385960487295276960467316726787444591184182159963556781314153247725615815854209706250562546669425845501069156763418149108923257781355156499367558017761278483830793035436748410815408267412968329022872074358855679282038740992787802679185494635507191048336477041237347194193076233225925341494867015835711033976851936946951408690805882640868703317893664778918098135474967605460454306138221997116735857798293700453241074315121977122530428882865431771076777710393534509844350357304710662010990464528249639496215301561153379290785980003920487754021086597745640539978271689389023717817010738205850098808761882276308568782806473612530893442551145936822729762083912873408361252066780534109015130094370918509547787077730167638434376091992379259150199781158555875710149401330077061753801611166505739059479380899652741437393144853178745066544846126870074072628939342981264802284914801774095906837891155935504472549640832308787753774340937726495125002934933090152361928769961391856465848058693776211778249449686331324762067700646071949130083568218747106605403604040109553905132714832579879700080155807288008229495309940364989530122260218530740973854118269941455068691512625988574591291433287735103326099028857345942745913934173377546150026878407613539173353511056686812680219266522760108419604603971058955745824684930778538423852988172759675784788712557438171188161279119537944628335842654890978598889849692964958382693449514973754801522971527446597133353227557669338327398000514244980076858326686247357490625306505220579402848344174893212488447457279228555013311867068086032842085532713112344316467631823151145771424413741715534935556585722793066912561787873836361512898540975163659139510310106483835697678718809603670516559810339900717510003402174414556439676639493358052381436807538829283363808346507478583148461684657220819846545541200261104712931026825599253324688110488692330251714858482334315876824661377737938845831966566839545918174391474815159756322029633203297327539422475330772658840567382056099135270898430866336528367040264625916148551795514013339770764257589744046685778929847503080)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464761279671267078083172524499752093102275526113627464883974662167732,3179141250915274771736566570172,696981373615767788967370575634328238169279,422944492147350503885765796899768055877916216346329086921762839996,5709682299702593722127815200954927312696253906,299847401789160625710833107,5709682299702593722127815200936890922611547604,4090423499148424518974465580501,696981374102476294813105850433238800834008,14136016815658123966111096238951808495748538896338378545390378311246618088,36601601242030566809066,168165922016074298747619160695182106092,28383405307592000490397844933664228744259458502722530220593476424838159853,1875129883051026158467137212397282170659536523418651221706147450441292261660466687]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13616585280230115047788735797862413853331291203480976688965975224055971402418604765537293760322324113146596182275953697547554164836605067700690427252215917258914550756177544639450315394122213398683259607289316965145520270749050571703408039158196515439157584876043449604593489620403876448752164252754025469703910763916905189396099331722621560165704373414719469844370461521800880287576966467819209505946222500110392028543582787524576774093533228961477956514722878351697522229765609766608534945938222574535670505156016862072644733209663846536872048375674083762936409980585320904435058531531124011371066505072350294213523030216874990612999646718482613482872796669847404670312315235696175734295836099163674271496036521215577079060586890460847724485754667214925060984055714587567200581450398780199218837137585823817547366407371867456011557757251807625964556098282593215820210935570862916943371724253815485033868299640811912017535576563995716937422618006418641150356701513751453468720406791301386976652958732051924637717106251984735527271350704253788322546777719249290647907418968689848022222960786598135112097071029958418338736592015978870369861695648565664845289172118040201413942778550826090633397230095274136900723140849133235832871677125388288322543840832225887742386098034589088069405223161402501826190738627924076155518508047937577331405430912660559686522985671790326880745636870740931042104096730088858791803846822430278871654020411162372249975665210465025735276993165270938102808462746385704026056126589054757909357677095269765530929975749806186307040199360569351096857432990793645139848828304772785569853619975322642312428515850400398194206368429244394694791173516930613389537216080092570851060471659690140222751251139493623919435268287368759941221677691334471950023443969583746685766779226436573615569743135067956882134170429697758958525775900196962017988778056697869803754720437579472698092867943978788403176619252880709169440658022480693330076795386887714769480426403516794609673523301990323877975255662804889509135041519198390255562541242595735485108631006504096027316890746577160945838899797735873510587381210908581363668235230576931049848170948502083487041633584495849418390688360099404266228133433826794930993909928672782453468856450964434587867888391453376715660271145450804298532533646225055695815949835483572357038336694966498960773700600070305839622263959735855134468959120507550554129112504424349556622027170353724568872542693416212186353685986575814430868618551685048279865451419688594071123870072134783671784439036207793226671258085344734547148882280995449254348396158051214436538649945370390504812325250574621786506705851804513102761386087057426667988660316516302723666386600118257681829501514531540958080102953176514857870098877273684693724230600266)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85080896432356078487782381040131939866,696981374102476294813105850431039777578609,422944492147350503885765796903756470131061573812134515859895787321,1328619227943772001274743282351073346625341,20528066698291410520885779509714752,28383378342708819716834289813268010753898160317632268350896199433033686874,3464771154707332600500470739571378625899810009601428232121084562808770,575684125768007586757528165213122043070810953779645325035990547211624698167230745020174136742536815747061,4587552755942307293466881488866184935917023085995227992542472402246403978450991906175998943091091073461854207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 195091594571004255160225186343296926289254837968823504452627966977253162779016182124449702160820594157582935787544188034080026981346054146348190787028658306346587792958346770838417041149410574790725989594783448497194898341876317856918493768359934702193975385305711435825139890532404239620053427251798127868585844594874716480021519292488848830881905219430343349056663571746297582490816536838712224206961977630835458074489402211505559989663999456929500365834425356850417487867800297247116923401786833968620022212818262278719039845949007009856463050582576273558591511217239415584960394931083844593139217476110598232094788948425580004835346377895385070386602197130148809882892732009706386701890806787880881050233410615441720169897820272020158327390257576119120118648106439202961289291013913055003371028484553837557535551450914190422307852826129094686155026404553239089936869128651422689658958646307490998162774846057885243331276961511721199463941874388099511028418815197041291142660492127374101571704557971038749669830818123190968332777104472142960032702587458418936852677825557333462248395569023244193308473612992241394914888933383551646223020552076935169638951260887292293897556823656810629974465706300194444309499326058536902869974577251847259797839497042049157162029202140028462039060673497629343354957163851380698328242991279872648488032637420944692257512949280999398670996212497540779688371570205691576423441073772236896687597329685517703695605689731831954573486270768759180518506098195374700263282468549760405076386120735538746564655218623192097423428758586331604240215546253381467412463293909149178848582602963956745335033241260659383893094291535107679170340965448423580786166165277852545624655445037577971852291892860802229784358918146999392179645406393920605112332149484370483520293868330862833348208116518457049222039012213584503948930964582122862467618170590020225485288103057079396477448399546420311774660283825331363134537310199571885433882639180010804671823974165644934726062541836815869810175719406548800527672749981538657743234181404532936479922958517893151209397117798588709548416045647634530886363796168822066123599816178525045967667747637470796144139599092799830348326100976623646770801582924794185739555699116182382173764166270618500149797827424140063029094400351718251271770819434753735430823755960248808913911938579385000199878405416096254650076574755278654471716444524648342552837517440164757189326952302558577966359319712585073365123021495850043651943288392365373636321212234929090501172014288781850427831041006373321864337994336131945070853843188549827562101102570567237494287836159241460357369006021905562034607918540300524893781711533225412298596048027078710187471585408613400762687716518152630198534102313039786651279880850158081345746847679220)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [85080896313483610685307660605617283221,93181791878082760168335137676431880933839791202456,85080896313483610685307660606423376026,411048357058066173695500444,696982703330749378297483459456909171990685,696981374102783355927101626065837685743774,308312391481967185406959775,166172485670591416561234960056685764770,218840368692951995351572644,2228558066273847025726294827173,10385851615277841612275916682862758,10385831759877228674468166723477673,304684285551311819914485931,3763492480676610673863373529260,2387020430027524740010880540846,2416730997464582686614689030319,3763492480381300674281539543218,3109856503120181183861853429939,3921925832277013384419533463733,34535493832798366834870,299848582507047065606693048,3109858921414632362678089490618,19148892559436573398894741836931259,365107256982870868519887037,2456354751456455269985401184450,4107742508908421315,90623628729530048255139889013749555142597866692811,295011108088942715088806092,164843582213152691453142989883599233231,11062454676903138689317994493897845575895490774,295012731672674566862414039,2228558065830944903022669635801,2416724951802412882353000194266,2337507670653596706381431480540,295010370201160965587345629,276877220776704463463424224,1350402616419696121848993155078676387995873,20122002480990677818005080740995301,34831632655242214121703,1350402616906632428007131507174839001293033,2456336613879325860250185900266,35126023839124121133293,32764840562511371804911,2357267556533577324573147832560,20690514167402155050174100419649777,11240925980682661040592045501507329392352108793,34978918342278345531643,23041728512206245164304390127395071,25962752060549764262578405214036225,3109856503562993133419739554050,3783299521305176813237878628611,28042438110221288939781,1361287663909043520254777381361671472128263,227305653569584767202828553,25962752021863400093072132722434314,272040040677724198036316427,25680714168521618858253,35420883505112438841617,1361294311509821439230304967554099048096021,14929656121781454110424799922888984,4209150892753006033583738462489,1350397299670140641832305699683062993658138,295009779833293012843766043,33208084954392925544733,3763492480381156550297638576414,67797605706495997293460516603259199776,37192905966481298563362,3783299521305176784648696471843,2416720116099134423836301369636,2268172147088005049414071230760,2297859734160186512993977934121,1350400621279340986644900518526367410430250,31289281261958731014443,2436561009897618968197820129581,276876482852898333780484398,1361294310941725786517125343276977799045423,164843582213153901116778306669683417392,304684728399169200084918579,34481304692310739782954165007098165,25962752021863400093087530717978935,305895130084535885419651385,20852842772501821809555395412173114,207960034568794951560470843,3892234614885201898028365324605,4143813095423582526,273244834714925284021346623,23041728512206245164304391738007872,168167626213903181131345639724951937347,2080011867345974132072969990744461946954053,388084079850297963568537926,85080734004727866412416634278225387848,37634727000958949564746,555407955725550533873889756378362844356940,2456351124088754623750327771469,15416493386690639870343116580036945,20365421138231644363140675460997459,5620305079047159135321445132250311042361598295,74445774203715787254945616538280206680,25475914804104092455817591959495003,6302364053537704108443346573379245522712061959426695668060,3783433726238289540885537300830,23909772878988867477855,2387033729982806295956517429601,696982703330798934589699265315005591986530,32617663014660034666851,374785156793719442013102437,3763492480676610709049088319846,3763492480381408725489834434919,1383073708244919693518825412260563230990698,24339485792427016597706669793255788,2822654423304230979103673426285,2832594202537151925979143676270,164839525671818093968869165560489484656,85080895838114635599865756829499793778,33059303711606328697204,25962752096817538851015077942567286,2337456890013122232409830596984,3466348180898894686956422930810,577178715886279451109385750502753301635452,19797493857452180447155474391048576,3763491271455481086042254516611,3109856504005751019983640273284,276871169560019785146933637,98524504454,229723357652873638582657420,2515794006491740208218066657677,25962752060549764298615998326022543,3070233959825051595825124319632,305895129976429699126927761,2456268906801565083612946899347,3763492480381156539303864476052,305885979526585640750293397,295005647150023188899537303,2387032521352044518912463151512,2387032521352242679496432886169,2416735833167915194939288625563,2476167837747515529981718929821,262368634679266714182951326,19554233678300153756698561294377375,116986019511631773278714811225905176993,23041778062448813709110373809430946,2436557382677474330519436206501,25962128096456822802563099775246758,28558890586300848794977315641631143,24339961183164980600127596876308904,579285906007988436431581652728403278976458865303760303301979677106,23041728536384761556596974963696051,9087618902005669670419954672148917,302264220284781517201023414,391706724553847431879598519,2228552017806835285576793924025,25962742176372263129407868882035131,2476144861367676229619079422396,2003805897119490486601946643012169627083199,272040631477986096472170947,212694653870081251430629978591428780484,25680714304861597835718,285334093019179959473775047,305893063778893483495563721,26714002272539253154251,164841797301674357781497504141376496079,742390227027977077510927077124071958757890021757034961,85080490189924980418096507144166089170,16950254236503935526301952709224730419492757971,213351479155266679680882796648219746777,25962752094399687139728229582414298,85080896432393562272676988942349214174,3070166259093691409269766529503,374785747035484401603125728,295005647204103770776642017,295010370201167567222088162,20122309490118501878728010797687268,74445774203715786664649797383481401830,284125314881608709078589927,257528356446190115056558568,291385954159734693022900713,272040779520321841877623275,67797524626382444011397843746247811565,3367337155682124784364033810927,22717170344465970757331703403487729,2505890488686466570416450970099,3070196483124643542324197761525,34978125583382422364662,478752777568851908727480824,33507511276721658901699567054594553,3169263123504034417097611059707,256319134469677043489350140,33060384707474399076862,2436553755900015453646563353087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3346265277360895435054562963077921383754077254390568466993569259154675017998817609014015265601775658848829077387246970535373458109938328474161802523821489511668950362308388883860176304631615797628068552509391406616073466707801137118220595361205212452236780928430425020144417945016477501335599941529861970760911477544745660305077648786458375441641466359474266363615462625454747494214382202578074272423602447829478357981240748437943464660918816420279009477297532763821483051993824381803259716878761047926384466226199119305992561460059745326598085308954851188530922739178406145860742790077810956457515958860343034784819923459655417397265881807870456601146014292039111630685018878114814132958825037856808927943531096261218663995833422020295138450176913414573117239931581428728360841064149559531786236741833089466765432972142003519367176528711449169088653951353442090490834958612915941168907752751842484926276848892865381918722654071015525404110177445650426188035930231650499772667822887721456105058753144936671010692608735804889457381275737725758568788823311734868090923542855152950058369503011038444426793573243599844102430362446778222544845033802117011172784813401782477565515147404830649322307604374709878178738033058339393558662076016071048350204216765993099133336377049868147796505820220055775603871055858856116779849248140842157753825204289537779331220611128437908216494607270553496387284594092616001247241087801233488403484218470094035009408005320635922795828440223478348834279789363153188618899406412070583894889172339030411665228051144305273165812426582375469599752394652192593137050989274752361858061452632135686426739872373636547475164249488297005857476628172177770082437271195167822983510488924543728302670005652856519796539115914831593763341737449113464554920557309136324722199588775130094926861215244648601738174488716424165405982545540532296955541196480643875167875332220296161454742297409740508713499863280337905089750730070415817419653831179471694395420059818848459245841492101918618442553313494146032565256811362280288227959437128270195951833352807097548548758031081750485237474446874505766777316392964178228990670216249661731617151832860410232600000514131475533327033275573294215882519467421525650897049557331369825156248655601504151193827543304525154862624029068592259258587842263087188320642709828536911505132354722976252149178144052354633670090829881404155439936406448913975993008825460815021610526799893067094145288984396477404438045890389125949135805354673767132370813837048453277222706885350163763616277171628913508158523042591814691703985553308474914148680145030201110698085016351941108401628259281225477742415067141104831675164717966315175462171334157417125257550044539222821330668031802072216035130074294701562038517620339586568720060698580745724715531839709907562092810843492299099349844372957750193141267294731973882027520423108951450089884627242248078361002523976299466997024887321000796132652626396033137243825617511842076729060998077377722964864443476939068776254055528369188750432103421393790145287764921182677483809919412119484195081548511428825120993536077398997883732569464731076730130173267896251124274386510482583401047455890151057338882980422637175524546253839642339765800116952287889621994586877964904741416611738279373257050180492856747698701126763761453619539943691461591984499710117509325171026823330037481532944948954322508365140704420970177455321780571984759500741381669228955343730150874489938421824829106796575255296739754276664987171385350399364265805750900615542242765780295985094446251732794134148183325233350425913091260)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [287758586387072645086880256,27894846130026611876354,3644650234838800546445638771204,3763492480380742148762907877893,222468326869545973665931793,2268149173217337386396398395922,2268149173217337386396398690835,243021246520722781740605973,308312391481989175639515676,3109856503120181183866148921885,10304702158946406833337084407161378,10142324010852117916111627854062121,23123185018779166221138430469644849,1372183347169914200114682729336362161316408,22717170333585490806856248589951545,37192869922289237238332,33797822254624552362558,276871759909884328860099135,273244834714931881091113536,222468326869541575619486273,299847400960540079474614851,299849023337181875510747716,25962752021863400093087526690988613,25962752021863400093087526422356550,19148456740462739556785849406530127,32616690140372225663569,5709682301696517132684382637595283649372758615,37192960029470452228697,265995560126495524787987037,307104351286022945397318239,680645826161727554313344410589044968661602,3927605124642087523,299847992139170315696349797,51652612997558112592486,37635645810052944601703,35421856282648058962536,37340443892473248227945,2545504568762772911539279897195,31436639006588096062062,37340461887071689810543,2456364423748726158127923995250,2456268905473309438313311773299,442483380261466868974723700,459410703171512495842435701,305895129976440694243205750,308308554216915279507202679,308303831273890294772245112,276876482798848542256013945,379621155166037737070305914,295004614078322860752020091,264782501767774642820326012,272039746358481350119563901,291385954105702490733388416,272040041236183747312165505,459410555597559907776635522,308311652477198167364379269,291384329711228145885454984,264782796915679820830974601,2456363213789078203247221777034,3109852876490368361153159930507,169496692059349989329195824765663453836,4209143639198070324804252410509,1881896165367509749794790810254,2971186667866548685143282328207,2812711000024906160495431033488,1109328479248702872074074792594,2812711000024906160493820420755,1267792054142494204109090366102,4090256657200985369275139728024,8600633083084024112648552952439449,20284578701906152033814639065146010,1350400623226977258043492092555193337979547,9087618921352024811390322480587420,85080896363065285472934564519535354525,85080896432395979681468193672747459230,85080734143368688331677951454622818975,166172810535768285987940306368754328224,85080734083947566003203784101304640161,253907698650631607918955630976775791266,70456386216586847059251190246918005411,85080733846238899944036504130804294316,15612209517943605191394862202922440310777488045,15612209523925131172426983630989572082039038638,14274186705065594804948363146619334659224281775,109617440305272269612466644128948348147298585486000,1017711554404873293105251045721857102048736365873603249,4961077789709088819756410569849516814822457746616255908024007530783410,305890702577699229794443955,305892915610443749014708916,299849172784620909687481014,3773371813323475103277914825400,37339633152170874708667,211586961295173613380838076,276871612173769171545465533,276871612173775768615232190,2297839181240535281210862248643,299840464011891867379540676,226095842306254599969645253,164842852412883154639260142427906515656,2505890488096026644871816946378,11062498237699132721466895818275778641971126987,2268132247813176961412035650252,2505890481159294193659815928527,2228535090779325331316591239889,2505892904176598281485359751891,305886274782577214113620692,20122002496708484432530109655425750,691534862065506381993547226121776928301787,1743228743095197694121862144792,307103760846097398615810852,11062378427728296437369604450114136916168024878,461847149182795861154800434,2416730997464690779602815689523,769331548924093447397890622651367622715311749434450761,696982698705854903083654755735878830334819,5709671416650001023973849292221371740106695524,3070244840157428127491186434917,927965128758554053046877837863546392833130854178595695,51026364404322498797459582100106473179884766248726818106909567,3109858921414632362679431144320,11062422007137458238175544802933047541504942979,90623138058661919496373256294899213328850330854296,299841054181480489164907417,10036544167209379842176495767230158657600889758,1350389986319470629367819221706856583668641,422944491828567486142834884849813461374114122302267420273334297588,769333011451744727852179742140467914236687068538086394,305895277892620658929312764,1822441189426233095544870544381,135596185166757242163398209494927549439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 119949805118410756083611505266955356502540075883239269673716487178707346277534222569948248558479038620698727489833234376662714506404783343102927296803226120230394294373476206265487450816847203969162264786345999674727347387313221055524344772232464723930726406682167291556481086635040018271201377821725716402864552665613923563478590498079932501981657669594799068032510930219278195008489486363853944316384337540232378355902928678523317617767318073145288742708103203593471592653918121381833708046297215376579970165710019142788240947948178510949422711215720065915021323125414893936611178592764667386170243689190226030989080682606032238416448958068302167589987846543952364080693865623156213049317602239256573840202599991862870490514132179882223304978653387825830878924358824325438500918449344372938073057626487882153915060179484738035031763546914691416539645411377409195737756752719432321990659050922337717101782243410126213828677046312819130648271537328131766685364414706119928947196177471348914153689178987091323952703992788217495347384445975274991202831721265529212278190069626241492077372870979320329343530099486684117378740556462156707914142407143831518529476227687405796272437784479556120734750874320843609412159396682356054692605172121901545729667447189416270840246781848425383317064802626205284269455039252405731432641925976232673601476280810432259122704300865525126323747648594160319832348620751475694821326704803968368865529760092953473773224503107649948280343159734524257926979593913772764722189763403729800267523682237759220194571509625035501970228207802562679729555554743011587176327126129826679988325444567635625486515992556387892855068957786241561205932609449782464202761966811874068202680278777311853075381721913444153334667808222749162720558838753145645583656942336005157699656800330564892886510370663882827477106504053266457085210986619344148920394139071557949504695902818383501829629638805493302863412474545057512028488644976159846206417787834212079904479784204203221166695761223677774956895534000044588451012150561405428515685373236906583046867466696585989057263658810611411977635546145893891863042199466669820201330529434584224204925864427546226991899280787658191492840008527791440230760255780676809671243859882841463720177948319708244978483982623554892012315976679899376011700150629451973227359193888818674278272809613287214128688169012258844051207232854620470696540935190242169733825225217138043675210229921476695572307847075731731021523636711054327360381680398944755861213241102217836494214128614913203975090654379116053950731861957692494584831030911254822720584155029290385870230900517668550094751621454935169053944497938352273936802576212304399124743287226729859081838318785735139210166813054783110536392814532618853731807715007675917667434288573231427517446271229476425664282522531608973768352812210524164739536567175978273176593780404975658781886890217821944492021209745627615931274991585046083098762320321235435594727121064019283811312233941750614329604019760344384548452660441708482629212068325743294796956951309147333941562771639728141036070111409407081486135733766774062997491063254079749466415999859077732715339642829292665172202758989433953897733012259210934986277097551989259252475476281408545722067566153899841161734831698598723278421744160158971136622144046119519058401057511906469350307874076439444707346485974970823097102230499060630180)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51628966287656333127904272505895978942233674998419397639152702,10385851542738602978499239236576345,374784418923954293264589915,19797890041790804217986280237180000,299839283726515924628972642,299834856075577276946228323,299849023607386843272225892,35420883443539787687017,164843420389682744896333567739530323052,374785747035486605189784686,461828554846755158048351344,1350402616419706028998150932270231980876915,1257898208186355214924024423540,1822466577016127052733388956789,164841878431326071605284682175029716088,2525695107773648283055474549881,2525695110135119790055116448890,3783299521305050719057461847164,37340209683300512244862,25975898278440523244672,10304583255039596334192866829476994,93912542587839905983464624802864488185831744087173,3763488851832612035582506214535,3763492480381246611295070233736,379621450331966117467989129,2387025266911683102404143883402,276871169560024181851694219,24502408684908899866776931010028685,305885389230764286928856207,295005647258153567937766544,2505890488095828387532166145170,299837513037307021778232467,307103760557867022464099477,37486918810581583504538,24502408684908899884795727566808219,2416686261453242200228716782750,1372180684819442497272825114518492808094879,23041411559657060924858603296433312,2971186667866800910915966477475,25962752021863695313034906113189031,85080896402679367467954523859485959336,85080734143406172115689785660422923435,473913974660849086315439276,2525657627235308526158152672429,25962752060549764262578407898850479,85080896313483610685433767993596617904,1053714924651991962367140609291533174364189976364360883,304684285785520993186751682,5709682299035464655925693369731698959655412931,90621219682750949649659658473303606031467936752837,305885831898583260891948230,213351478877943934578174558548930471117,276871759909884336914474190,2416716485631804297076852040911,2030447760270347919835995940051,696981373372557189079511717144487114220757,94229996758,227305210955813391914640599,555404633466976318524456586304367589532889,2971255575900451019048085759194,276871169560024183193871579,7061745375082161372,212796772756637965832398045,85075865770817532749033080858889463007,168167626213910435128985185269029414112,4090275999424091667344141690082,253902021709162212166837475,1377627863255717949502004456877872362824936,1350402616906632412285045031832135879369965,139579116047406914187329197901857014482057622168816,3109815400085126236027799545073,3109815400085126236027799643378,268405146651481248755066100,3119687488328099291270843737333,45749042318667342390519,2822581878899608025295053923576,11061823031072063566002955951955729656326595835,3783299521305122741461758977278,1350348773760546732189509639378071921501439,295010370147117773816505601,4209143639198070324807473800450,270822702007711306288637187,305894834918598713490023684,3109849250008075445639591142661,1109328481019049873395005072649,276876482798848542251853066,305894834918607511730529548,1350320193898105833318794412369147886445840,3892383314825986852212694983953,3852769233568854683415923008786,3971611477340251189806238934291,4040936119541529680242276705556,3922093875770133173851960780053,3971611477341548384847925749014,3852769233570151878457609823511,3892383314827284047254381798680,4050839639854515527399782884633,3931997396083119021009466959130,32129793030309373880237804083389723,31886404121111806336780658998682908,11061823028414500000455683847007414453587911965,1350320194222664001059068567131459384648990,164834008143267802652230161389550249249,20121338884676245152658501248722210,40641149450760416234524857434670341579224718839149471669030267479742620963,1350320194222782857811426331300392044012836,3922093876213107206811306272037,1350320193898095935843995355697960357864743,11061850262967554843078675588382540542844806440,268409573870058940658459946,1328622551581758064150386448958562048550191,164844069010805937528557847453176014128,1350402615040284268275646059953129719440691,1350402613336522240233946066489203585361206,295009779797226828402894136,56377825827973983315268,299840317266700586930939206,295005647258153567938291015,25962752060549764244564007510254921,411048357058066157857318219,3367337155829698736953710191949,164841553992015084721425277990795322702,227304768017763045266859354,1361294309886763169215182558217722312533475,2476177510334664025948669978084,1388516896563130455956341294404259360286181,1916702915783829464412121803398435084117479,3109849250008075445639590815208,2337458097758242126733981033961,222468326869545947089905130,3476435461627396274888276059627,6302385011106655692138786125924734432499841568456034919916,11061823028414500000461729804523262478970398189,25962752079892577376419072032876015,8337518088687819732249149063098424945861793006754728191472,85080895838113426231216180445368460786,2416686261453242209030447605235,229719372543494804548068854,33059159596418252842488,2139420334092826162652007114233,164843419934068822053935327688787764732,1822460534305670535827316450813,164844068971187020420266974388265166334,1350402613011964071283565248256976187303423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 78654292131506613609785274132904729411807858211187064097462736904904834761565142152738022312066489415663580367793396782076548773391186411388335862640965358997927901124960486275279997679520382555883757126009164835267462945077010733057545412132853851437863922087674552201872325650110107881034042560841484862319205618120926119541813509558467590493627120626768885695168037251972155917804036403589083785106999212690471270188785161269961004274502179974063263047601060530068717536352439020188664513114930972124575916094498710010861317555236232534733090817225370479422585156909596114335590429637893606696530370609318605142997154812087286955714436806351476734576659685008234976530907386610982909779776377217547815751915178789025780406798958870457242735648960951811140372149731393081302301359498208221456775972073534097575828305308478211520881418449300389349499852027564686241736857951808961817674041556455042616262173251212522446153324374147634322484798228100234470095243464439725320858610933013611773844276112123019050970656690997559595626233565731524016185165767783604856314773204679915133975235475778997997817825346433299039041299638595839344874825601376720689294330995920879029640571641384451870490035743455178450191647530444694602339657367406911929613074997400077844058145623560059196350635590138309329098914900052760090520711365945373510440924918735209584195297529477109562314534051532944925714322765775378191070465919347428223743360836766296471803286118313299079607892686942036774900102664954478793048248412061680576698430300268380470794063481421059964213532236054955135863129418906153904743185133353753398150399054783709943736054623088311787276644677149358405705397984538474423832340512718852449746767440630536950175438224123397872587412605111214340127933987026919783101972798972427074785568999036500383458510667199079728381132020531678720340114011942751720127286565896447290320780352764343162627586575670268097697926714877991568438780956796441206587938819238884354576664284274808328857014172538432037601783284198265858147756848517127127179280581970959093808732768851766784383067735171895450053200301877789820798166332651480103244386657154550569477176736617629542112124218363587176198493542921405910803686072543185149421268618816183290395783840889401104140766681995629587689963592322153683032760743444292994483911481817463888873478359615699400699588873480854988779168455319036941990675609860175506588316528712710133225528751520318679285267927637004604607808135964145469495898971772870813466944442927992745774510906447543159108827838532752815206444516357129748776936423716429304679494067269018829635141380847316334576915760342467407864258429804236448629389331243073864376038298741721517780818728462318283996209573569322530026614320541924011872342260802734547679126619472743319145771337189518278713311902515872615312293534868108745778072056783778315558603202887304002827916495498990578976522378141636105991061689160696352567936747563392252230481204932203285839129013586623148191173407625041108259731228188799675473159572120985200370116489690740328706181764688943114902727343969038177385791940898826808042574977820777490001716883702004210545152563698700341634583138101659521772798990726135421267013452002487552336927361899791816160310929186315505766914782310224638522097350739373152399975838697872483617185741757712243784985759152615247875694968869521865020482280260359820711668589889690412803126537274242088110579035530111387042728)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [642511599809138600658772494793726065518126,411052931922660649335399985,2416724952245188803124070229697,93181791578594396056510331814457416904836067894990,1822439979614915722181572044495,162184315222353895374032518914072782547,22067737062483081221959263700821720,960849642111882404584377391150185955518780958546699999,302264220284781517737895648,1742414550713196963049249834120409433253602,769333376827213950274568567307707100642422857319491299,3070215825937757376390993782515,26861594019615182006005,307607415238987955858482478132530914067580004484004244354096628129874011432698,513810151120622790387410683,365111831775401148487542525,117293357210999854917371566770408546053755241867007,11330128963470706646577711654295214119666329344,274490611761449387114373338842778412804,1017763438560579315503696056674242734803610174719469319,274490611761449387114373297056504293130,5709518932262241315602464264299583217519503116,299847252377682208361981709,2456363207295680167516313986831,1350397299426583326841211017066968170374933,37635321559668350363414,289508606417617851521185538175293928450315417542402631331910783707992334018329,164843420340159094120397157000177002266,1388516896563130455957964607882745800828699,276870284008211258962716446,11463971551604790058553810532699351082895124256,93181791834521964660952056567797138620761799141154,31436620943808122169125,769331547452189813134149227833289888534884194372724519,257528946742000473761556264,295010370093037186571708201,3763492480381300654490329720618,1350402616906632413499874097846699228407595,2416677798529620899475105621805,11062476444337633230873224004556826645083465529,2337507670653596743769121793850,2371654503773125439661551928732007861106715002962057283881229223438911898165094208,1881881656486534715200091137857,1350384003495405479091336838639145648400194,1350362735198386289474316410871327357675332,1350362735604103812234769320640955190880070,5709671416650001301315939864410575332089276231,299840317374745192787879752,2456330566888990515666221803347,31436566948994058135382,696981374102753636903678039636835883296600,51227231644885806856956264615356776370274380970974544290162594,28383418779336204144770318956624687615260931402011756162051866317783214044,15603897606241130514092563395000821759686353107926217815748445303859310325452468299762,1792741509553738363145053382647,1350393311417790172823098460935337155504120,7847227311589988588559866300362485195891549600132297795580,742369764756043913094356934954654916801470253392373759]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 31384990993198702408363172625120215509161002881487928500646440990992304695780331018491278614457698598814357655029910522111787652614243254252363164539642866255984182998958403835233043779551416132132647915890293687568969053533072983786297657353373844839441382674538585566262591044092765171206267178488465323824481118492264338801260071799432664719469685141963442590965603205031765618537262773871248681012415562132820705109163379798589149599852879141807266523241739243616980410592116633160679862610577672898894204556719343848598032513482627642120405256045883047077192863192193547556281784240930579260600756113334854385280012338960342617227234111387929623112102431675520143422055035709517827885557985322675138622810353500229038966234987988019662315956273590611031614975648962167806071284326994533584846877255382170805864929865928826888504703156666450018158405162335091044126089158826166059793988406717735798088162075031288714662893690287382041439384757370319876434628368932060458180077407220166925465720461368805219611686916481591079573961906413231472679882094602169889740262756732540940330316249471309106980270567652926251622664203047566526343214402828260889628312230324645405281339441044746706466960744099134421081502847853841040252866731519583615580755976153887843918130146994391113479571203594276844934979684213764641173200645357193670397895398399996204427658197022706225916131892756525356885603296619214389183386566094452106943430974639842567977620052593052143628608043011517928084590083594494246586721546552724693676834184014923436005762228251397790768453195535303179025045673206544292660186672519010461273655825371944849736802764615402694966297956844109457708174337286579205989292000695176088548375781861942141046118514933811611066430595230791652484416230128623799758423192130829630372756446358605846807523620548395160763879180121903541886754249322201857962164537802242285153379524247988628094375132461404316416558475624737921983536372883608159558331518674944016546930558798470951443647802616332219986513152162690300546316430146756039173998909736114462090391405625502146125241184298551704768302371901669313646582776853620297783795161730265553572259280054562660964811002466542335983940761966032510756357095779829085824209220455457793490628591793762658892119368453453152138021416985552427824503887094382028392001765121196638501202337212619281516857732930612863418827381913583012565170580612000745231588848520020055056406058923738336180473700729602414507091067444771390730205444195799016232116803068618617640852053987261367801816895754780961644830844122824377576194415508972292858263796896555293445304056560901093672309444167616448500647604182639267718550968921911058875844975200550607922968188218967539938641041287117104315102809272701545342542284259499054977159746364703600541312575251390871537302795591743303287900582439932562703189348593628413450120736010312885334278051389207966182551343823302676061206036207585526465873481664533282587044189162926955961229285480047963152083578970126190172)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11062171530068575040898684285538512006659614721,144901268014102835470890397018098182315,11062498222410008725714092523136038653262571697,11374730415980063919484700934405597469173622962,2297839180797813474023931685044,229721734285345357396650166,696981374102753636903678039636835883821239,85080733578840224238141605506566138042,3179184781838457049551477844155,579274657343784501690655370805927760746330578144090486994442528958,46773672863008129773232949350451117808849588758746,252580904543996712395385896879654742238,1822452069758609631605758142687,164843420340160308949463171563526039776,304685907207250112625551585,3763492480381408787072150284514,3763492480381246578311063054564,257527913670236370182449381,17282643431280419404746526927562983,2248670961509874850176664857702510758209782,84416120086088964778571294673829013751,29856974723800339790466972788238585,927942107922260384127568542028906400044992442983491835,11062160636376884335910285560286972542755547392,11062454676903138689332502341801153453094611201,252571818856393613757007678943158774019,232516856212301641442578457145976835872314439667261551439455053055535216503050,51628966188878552671805034286369265802264768817353911337494798,299840464462251830116395280,6302364054268767137541577461244683520383152715112517642514,20122260003954167528436735651096852,526859289203391141149380447996189729151819044812237080,19960307762851802840660115499067674,30992789678531565876379096182630683,1350393311417790171614172677349504999762205,90622558043256196671081654172441470983612318787875,22716853391916786698027702912461096,92816416359818462761120731524583170244815098915118,257528356446190115055905071,422944492098199896176188239448673775741597993369927412923633674551,291385805829104797376522553,473914123135642561435085114,2456330566888990515668637722940,295009337021345646195943741,11062454650980515176540266703731273984613558594,16530282385046878005573,85080896432356078045114555475004664137,18256347675284002096995674394077514,696981373615817306568941990845324203043148,1904772652152892512811117987687219104983697583573180690085333604632831245469788501,90623851698840496617074699520443900018796057602394,20122259999118463997752442510649692,2074446389646443494611022332146170054322534,28383324399767171648956405511291073798987537536963520631061552362007996927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 80798907868133697674153328612018224586372610161450218793261268429067717941804973823443681901150242551693561069134028143576716204145373165987286181244012975359639354017656604188328245728375421389887795982755275984579921309529866847571417548958781526036760186206683041583541395481720187989647435428089923802506059527953511140727793572428709325839335176894942077836313287729828797763946516219000892499810362900737573458565289281219282052229016091695834573630548402736245674901484058711011814520501053707033367413357104720978262521292834055520697128210053619029540037056384166385080411735285136544440280760417222534523330845179196728861280414580406259022812045558220794608039839224356142144186623807138713680345001922255119892644820062130819268473985814904369263872742278431452394187436377682165418032643368281667443392859778043836518632005101360088940057228317562634025588889737524247440539410241126919292841887499540023690101546773029730057209998765153824946807968012467505358527831303504668751279267570717057200531191530081555062941388916821982895364914090120211924728099396897635632966109140762195285011907744787976235243566593883194877792804800808781617823667991661050371097091534999174638036007715441402884422362634413520213019405595692700276010936976551855207251608254868595957337236994226495967520555739505810874421389399037333180256381595816320520680270448215157700064700650186965575232994545171330275770537194428784633622723464129433776421214087242604696840590885898324530842558959003373217852804984969389594653722745637583963554533639730727012633510240888002800676669392224171416540685325851401599124991605918647012292411288335706504163734595820506502162115253635812380110168607348230252745426707189004379577176221736668493856262130415513058139939988264192914139235113603215711748329191828948829976963291658641448876766906475244413448587833742287733220130079404634159584084240791556741807461733661486888841252809748651984361248334281551420651730540164741576786115057076835477056297817303513794201026313824217055073053976672488210140228519170869295360875146978292479914670416347410648310552406592609171216014271491085943950130706243273513883399174564794855545633055714384066228292907432501738509670620731481049959514857162023221531631313810014320007323902514351429507699186460261449765908111388135421717304124968417006611084586521020294145247089070270684710551127078894482372865534710433233917192631853631911265228892206104013333353659372460783021960215041089100701167287579903188435875234818579460009160973826430284723637924812338375023080378726872487372249501463634577566805410164372626679908266250926710543350222149337132418573922823855740317292722645796734537129816474771300943407708563206186273064860993970305176994359209442814677545970563031343036913255089458376354979178174461861586440281589037947387872263552249675407105716862866739403862708537964841949360760269747256116250840597662712385240131051354469862136050990941001933011136274533878561699287344322837284396880)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [31436512846421143693828,6302364052805302980187359877680736699776820015762768833185,769333376827045170220575781829829266837136700286610082,769333376827241172863922242384784170611017398776408739,769333376827175838649473422199799202686390499279809188,769333376827208505756697832292291686648703949028108965,33207976850400554953383,37340155633507915410088,37339525052583531096745,27747164064665387051690,34831578539479455083179,308307963849053923833490092,27452034081501942360749,308310325320560923475389102,305891440447448977056443055,247857392611126455057885872,295004613916182279050865329,459410260233429169751370418,285340291827831633759873715,20122428395236304034607551588608692,2169098254481609867387779132085,6302364036728338949194950474410310766878023537274647390903,10385802025136883935279261779667640,10385831759876785952599403114965689,10385831768339709429784969992776378,1350393311418146757589788165924190280231611,1350387991666051811202344293226822816770748,10142413171556249846133802480872125,33507134947786305012361049418705598,8276074915343749669611879468182207,1388516896481941390375219816382129323649728,10385831735697826784416854743263937,85080895838114635157125884663571360450,11062160605139782976713992061709217566643202755,1372160081785507831076795105509058462755524,83086648671663730686843616574586759877,83086648671663730686843616574586235590,696982702518977619131554366400334152903368,124238700996155162547383003198550839099491539430089,128627310138182612593645093906624390137673543363274,289508606417617851521185538175293928357753296260016757076914286674928789793483,33797804233626825140941,422945496728794527584612078998607112095436819564185769413836712655,20121943076795229423996365050751697,1372183347169617082408320989303775372815059,4090226434055945436083524840149,7850815194895731525790035860021832720237734617,4583707678898989496506489487438991276989944721869364516547640669973211,302264220266747311642553052,295005499630151183516183262,3763488853160777663870545046240,2268149173217337386396398955250,3763492480381300689674701810420,90618454308664605031199639260223747477221587233525,270825063713431874027039480,10304702155318891090317716774365945,1350365393654417473387614372427847077473022,73927757273220356518862452668350244769117824677113182405470978,297428516988302005459692291,28883300218163141336404689796868868,303466651949645713753877255,2169089789344289188200529373960,299834856075471715239373636,422945697595972234265145545830028393375335415688539562426118351739,36602447800010035342204,422944492220799539445459337222324270462548895470995443646928432126,2456359587897873815190732811263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4974003325620967222963675260337279500031506236077010049503306296032011021992627502138215180330414146446663414721912003549562637257614969017563387610210022637376425298920803040339134979316799730511887813782918544652985101815405609259614278642951192655052428396675054816414456379581260269781916770632343867218314740741962135359685580285996914074541433526577818452972542603121342340484248227106070613169825832539348345853519438794691878022203493410595886626236099895562589485822724096913105092475154289114490929248943505602319267783149956265172889873750220239163310976985233624630885137239004304130734427065226474725208815498003607860391310578422593548394015382144921698525429676201403959872102860528175573101563832378183436193917395216176411128304146598178550503047835290652795897827339441554973684325418229022329307975816070181500777730903905104754407748381055641841232723843089071737095955286783891610745964872842273996588935785378763318376237609496573334395661748380052832924914824641896770199735308832045939589878339054110785374443868070461999821775337121962406494719350925903685996009409511242109384642739727795528951967637385724594326649553237918006741193843035564634494166117067721283750891838061495091511685505216592828913496884512583001584514974775043369585416027907673763063298829754123698152680466660357487051743431225669052077464207263285490890068452642882104341152250121569581126600744258767336513774824583815766339697183588833125653922839286505267572470297227221636727143742103969022639776369475847090660120757181444679942420359114680704010192778856054526321214685148394433631662226451714832080989152403242249256999213263977918779917875996756272806180236421049040806043140458840258958276010843406550480257458518065178620903371672685520611006098222299925398371165863061377269293864467276275726013896181898268977404522166308471935730911181613680566092258254089762163707480326589907463727980685644205923776715949281730090196058177095281213542282241232019790040791361062472237791052805645766132020526454459211796351750053728535890445070833321602206718801334257474192129294856583703426135888339581303107920495147235642720692693835892557320960748182705263603157493282280366449457075001414588542300354799718137882814027635177423513758309259428482159791061508610813222896246507859207343137789314570550923157952428739652828306009060216926416162406458891881702396861407970553556651218636484778717517245211823557318811472387641692732624675079164804588683087973551113511365173702973495216741952284002949845703686946454332674847001791634652142416741539992339075061612383835977845913450235444579069714552254636123616795005403419828185959698151151320275774895815163142548433634863979123192812752235973435843572858911085115678188604681622818706604792481220236353066862747189714376885241930784605203789943717337915640054459501828866400062667588436882049039988659501458270686101061426448161701450922423116460554909597016098071383696926016969822681405360570568198716678505068902334197795335761984941133630574279862974105573860822575279831317984873712816926490565021032)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2525669720921750189604904676399,2476177510334555939558418132081,289508606417617851521185538175293928357753296260016758286282864176124012702835,122303742949633672072599960972804926580,2060145019782139935793348881533,2179031999269656954806230363330,28558900523671824005096063351303461,11061823035725659793847612214382781674463374644,164843257833266453970328449129794776375,33060384707474399079781,10385831787687245000189298854505830,769331547452189813133986968556461414032102460226448806,295011108070930515604155815,18421112516688894822164840085714179127134563752,769333011451565052116305487900139258908362486118788521,34481364113432625427155368811212202,3109852884902137712962876288428,51629088956154233358376124659102701874250441629526934216945082,12283359686047126147260633755373151385325058239916719268287692992713651640993838860549846296899037,1073227606522176920565363177534242727011298402098845667445219743199375076500395653780562526274921503099486194490744032920351706680524701819940351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 284936682612648113783197013678756351602185962640961420113480484710627694957084671975909547563037744243664705396017000558736483561123822196789004185068832158336811090234969600584843632559843411855507960244848532558977067720010394047030818945954253906534183994281782775749567313042334876867980220641157896725747648943063106762967526618291921564951954551165797708903683338906049989184711063906761566345235091798420755913448509889662601206749705449891120173324929952329068177843211769743526478131490534704544306365733075827161048192500370527135544879918434123300899765363888201489691215925057780650141930510909384606169180367532444311861696641849952991760478191980114756299438853224929926907378935279047253730005493373358503615540622362800055354105160514035724214699837425914296095583905415422682016890579233839004190582914925327837634976894488003557112092054652906418832362056753856138786042479165733401044442646027430173300851484038679257183344267569253471233273863972285478245667020082814804133994634972605275072047372707232565970331306591144075144269367610919728641807918491270674200441803191127774932992873622998566148843512910178705022362145132915336629984817487401204757985462339570878574881146914075068191437254151933174329850701639318889612353216834754803456123178886838829507347253396763995825065565811816152179757119057352782586865953957761324765067448779244452917741622967767719151782551484439356584235260840594248358024712574274444471751123170449160447091777009738744991121668725743485762005825159624463994210156083140651163131431967063275067460061505787609166979336688809949052074315877083944235289333535875837687861450506738065669660586993891513338543884922171098762301782412412735476653411053170770928114610695935778930503289589258788630255346343442965833873862500038267932736516235414980240156169365254366090681300455292137857861870614019507003820830573336145260728759865436712814404126114350720896343370345153142859351246554778087147892320927057816881472136009615721400100881661690007562532132065388538614555832185444305804263035871000747111809442528552375318345730031126755608434533432954389303718526154121829341506112914922860476735726238625146060765661940124310603137686612363421942735585804034900020396253044844846501335920872777039637097903872549193228058510903466717388435540138057392434303036626211428095669972025660907437119614163442101121960294479012544287292109620040507643504786994005948507862031509223492789058556015939456423036975540855609694770558897142098358231344291980204270968804562076769970341611139097365265742491436506465876246399576224707675864330369018317000319940832034836927802314297987293894684455455512331063172664788622991936943396200271094387599835376441073634179775173365335802746418977076146694134519104720751831754214291203215247037785498343229174190026935412038989115872856984966404518930885631419219923895966185333572788629896787438039745690475969405251280756583921)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2248670961509864946656350574660313175961162,696982702600533162113296851814684260576844,93912542413597389298582393622614828512145094651583,299848582218779310354607808,308310325320560923475488449,2159197151871067814095174741708,304684285605361614123314900,2297896001934756937470709083861,1383072382911007831883898198987164827954909,3525793483662492838916586090207,336095397918854265183121121,20447016290455841378974566117945059,295005647204103772118822628,295005056854223827994554086,164844068971187020420357046380812578535,8632032662754470944419705973442572006786995300586167906067,70455412472758985807693058785398697748,1219692974476195613832425644657871460052758,81853548197512646098876070337838983211500058881821,2521057822779411042593951416334813894125250345552741872133176826965839,422944492122719824830042461173102488786871844102229841630418874247,1383072382911384221267167607598287288184715,422944492196414306436300269872006378849857463270235969550984064918,51628966323574197545359952717469444869339308983555379849768855,38633379249281749164433588650849794545951525110061690289969035670736330496636747468281226785672546322988109803465,422944492122719824830042401283405910701702274548298933639213658108,957919333425423778934229238792822606893868258159407103]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 26960317200827090246560925933909063903987055069125835991223722241608699342750372554965918929987226036008816338201084349305697275376445425438109824548142578631784104595341947738749387839852579512085662254885145606505641346144689171368493008546340662309911512916615652221279159579351920000793214858884734935660225316773434027037951522023758194226969210280603529067385719812882036934354956304351325679391202988915208314123226780628813372919364609695501297215126297014877451454261729764198876557622489253734486423003142684104945754466705806013610418238889676661213426717551064976509656200630936196069410196700848199542027309953355730806582473940278757192394121746460184146678133685148053507404426752106856655324428675214604341172068451968858522248785467267457233969143516294056878671704498532570182116280809907316865185021204329319506083419217609089450738405565617907717756377357008477116136384289715924643039865498126257051231092451249491779037519220835220906578883833786738726948497130629400933291491617348281280482495079321156447912570600833193508187751727615197368989470883636241674290256345505941542790753511654216166998957115902937715034509579557979366454790989061441726439510364014519856872743186281352303885973619391568884112507096611246519640551161459669429158009857945849797253234085815596794234409831047926973269907995294473719034036891661171943244244611634303295296152653875490316343221392552187238442052716879652546121902694485502341880977896076683962929741234322773708948971581177470895561701078644302091269364324298932834573864135069161722971275541568809631207923327359901466912605035780365838054066751773398285978961698218007947213061591915829511896654549872801746322108453310006050211378907558556188259444904589335937570608137560179841657048655492847805610149503248926416451826476610983460676945776534206236599152349101681485871974368450941751875375394906001767359016907385889432552662263946409219428119027410011288549783316061154639698783125155821081813111722498354186251575323424756680228794838063666632417411617594249414619039496210225043705820518517721844883069219708551093810029321642666737036676111900752292375562634020023017090278642980717249313983753508030188366155309744397395934933869362684458749082733452053626407192718648848910471962328612089876619514031899702965349196072252115678847663492895255801483354441051918802689229293376359936740988625642861549041471109383457946758047279216555831563131544799745007302193555705959878919297846230367577365666508512548529845567986198312395037617000827954797235191966197330499661686879026081703024596369507258111156300910076371106382947771408615797679406829816956067702100307209874995342094918847101261643996434710468726916624590249825842840910851265720198830743891396692997125277358440443041127775987477858420643541333423707585612911694099456893771730194930533109842616202768482968146624213790245596)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302364053170678389520084471386972065080229277070095462446,147561671156641343425593460808686710833,2297893584083135722607916265523,33797804220431612358708,2515794006491740214815136428089,1361291651836667374627295466815746541367355,15416493386689754300513593473183812,275656339322847180016234566,11062394778566172755591566867495742071295979600,1742405908783489147590041849003479107809363,1350394639753359954523472505497170405503060,1350394639753359954523472451453974877057109,20122567013083910140591123516403801,273244834823031467629719709,289508606417617851521185538178947816408020179004992464934246138808771453825189,51629113476070829378069515332209570802872835238322529786311083,25962752060549764298615999131726252,25962752021863400147130726514438582,3464761270430147186478963836856741255612206398087772534806050908320246,6253324199152820506454835960648202270031769513536557691388,2971262836539134610507590676989,90619524826114531688538053507832918387593139106303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 44422216892635035474438837516173056860111065639243123097417403000389239117966659326530437823855121539208698723493424860667986089971433711869594113975723524568691061822543824027639860662591223505637133168180319387232080127278818199816358068494811752520622602585736033868050284643854750679736796628010307548265336841151964214340661587865762251149737323330260082432547064181687282169426840931829141079373456086009350967265382265681963517279430533455323522875695605916004727889703555989855929708038764219151490384586625072939482819359444700220999786066049572290604980796850193711049692574971725878520911894730636206668411579811919477944280085180923330315148370838966933152220974352027065551340533936796877646604051909391854255037552037305029822273694188295067086848431465567958193001301381080954891979946084191138841415953600667293457582767017996688756650900456813585940647642411460042023587244691411541084437562894530429367148618972214798852568129089381231718692546884783907181953577811615663623005633411975302059892874548463550893591775458215422899886575185715905893073378924556500453733588066883776029267513380126633838187262705147783315292267147185510932130001428321256047907236846123670311109573505634527812931394544822066868985778977653826635293033832838536720274503763442450921893505746168511080681982270343766551467941760119701530769214492520187701478848811922232386649563033638707723745078037690311867681811320726731607604475258364447562911786351074970090909282459610425769903595924590897337798505466681829374360581961293066505716905914698832319106670413873014263154907715611067431922919429335582420915998261360072102516603746333689478834292886010821998999893343721106729953901271535432889233198946552442622099234223990101998377975155096898617706120806116046138690700264452877300355393889443335838764560350033897657975474610720846929390741387831536788204159626370871685749331908359323468092749015184624738111305971405502692435218183591749130352716706426668748033797275837738984117674302876685703596507754250726825832284964064315338524584909083836926974892165354043478774444227376544964254460332362062701119784871550390583287372463386713711710320052855168954381679444959997857005670841132754150115299520916725201254047259752077674205152210265909544395738162623401007795044892782332545038328626298339906268582468634743813156407463580639403834592094235668232490784523236507799605397703265484110180133640890821414246851960372625415373433426019677655728779063690522002446893382862670832313795050662855757509589740394441362653887741538592842715135077656550186129119963573302633064035355042073147625938691190096534136251590479159904184725492479195583708564482760836413624727443641248417287706423219658860882496768322996496119568896339839515139239212128212094155364326530624336851976009254352233983280469880684014946390951643887715760)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1822459324789465032247671534154,24340010752750362258767647353648008,1350400621279340986644900518585746138608522,147561914545556587245638548175702143891,257528946796050267701949333,11061823020437265954907996694794441072299881367,680636519618447659082907559281480765584280,2525695110135119783458046686105,257528356446190116398085018,769331547452189813132851123870618538370608853569942427,2416730996874286876269943763868,164842284138936847196832519576809649055,90618454270542344164768904158320796238928410719136,3464761276858046489073524993787141575547804340353120325968659720614817,3666960855969372752830064819705179875611529625545132731812028294050726,73926506804749495293337272144682156658050912509263289814135722,6081322480735799884908353499799491575454415071104434353098,2080014525801965721247528984259043729519563,20528254818029717799703176265085900,6228618657594446029289611686328234645205036274224903140316,183034015453239500032275366923833144204189940168799096242479402919824093880291982821176287,29856974723800339592255804840260577,3783299521305122776650426037219,33507798548936882687172607150044138,2080014525801965701908995551081076813116396,66506085854858568465702016478320282117978752726002,577186026640394930730451489603182613705719,3410841384326944467490565155090548847368858375868692844432837573522431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 458807477866217217942142991800734315522699995802159717594094855732011380866812963213404037036147883579408152078554926839513800621886355509465482408654225618171043304084319195656920626392794282583004247035336408363044513755892566422791861004298815592817844485518228619869349120876990772901744111920910541869429116402460471019104469981699039381664559788077694753157661445367560880934533458371477841219561345407360748238940252252296824017762633331559927215321600033369991092527866683913398382775036066789013584955000849952358394747278308377159292489992550190497459772792335151806575269445878595368678085704026546772673462353715505453330498527944514034628926615023232955952064335781912305875505414957410671012700240871959154467887028121272506816577478677265796575739836951225758575643754957373112962362436193023108592468503640693121672712676450901130401346157290129354505182906036817872330401297603469044052661594333918022319626934877406980336289898309043844985790563589338334241838238059466908114364861666319083983882891166748923058682474381066274167456656563249730067748013313570109597673399559339073449743171571430920220523507661921292496714036721087521241714001390561218234844292407037712460223708574381118274177909309331714996792918374955857375302784332706868852116313467127319262083355675307380862030980477146308202807159242264483920861058799770865531637374937815591560655810213353528212474402252001673376826861124407747889365810898999525458668323555067121956287379446891932966517643767427542254724447014616435500938362092273375405226479169180091540360416356593483653312628062563722140724536087400112146985781189877217675295413280777507830783045336933738878084884082564918461806249930525642839848267100009893579114428789550773969967991732963148269267471042899763919628055426086817243381105713550756364113118556550247721387090630415935413956866584469203053360203524982049878891596102900262908779464768308708537138423206213493452146156070232904297511921701354086279187465988875530237189855475849901768953274960114931824442172241575483396421908685672589312092789929605559359154553695440577704584346748178205804250268221982355132330469879160375375676874301883095715255747183389122194494472152621531738672815505841904888347249069102242231997788957167307616476669579681985110527162818725209146184608862252313973073858489949153459986157073844374671334379609615970581384682695104260799046566511829202272514054320268688085573098936998275013308566244321587753550876014479167432448538585967029390876826729142733092324213346090084007804290862754967257207970664262907432595551905519217084773423921047908680679668374819539800699792639865645612101906620734930554058548643430562802295135178041233346092083974120029771424830792240471107747365270131196866846154926985019970777730102417775333994425413882449633185575436141980575243491272342606359466017326134888025842747078300923924663162768788)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51628966188878552671805040932752990275218170367991031085839374,18214373762418127501251434094838523143227552064991063949063578871706500951847936930962,299840317122543610431288478,6081660747121142376977173927762803496833862800359479326023,473909547334149812540028329,3138889131154653661585979077023686343558736944697031472565,769331549593115798036897175297818559188431631306110391,6302385011106655452576012048249164988091911339704593593784,28383324380021116985609888671961930799733767354056605401261742446936503794,1010489712822634238136791294107288560884479799423419802157652893636805823025588574500831540735]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12654622369100178045015630265169779176335062492596144368582344064891830063933418582798185821174315455221747336154563879611769785934152228711683385226711914980938789254465534182111387843939956023121923761468409602586453040230567817953439568206402321005001028275917038460372346225975842318507654620502079116416915652233832220686397908528268967150291420649150370382447878109705548255029516631667133558470575148628166228151086518387705482834022340362220784179385171589940446404907632378555656432956066422524133804470100925297047879279112333792955059605177076968176279679663087380765221969804390295759271373136525327654977886982176337853123152967283065119618633097567311438586860228273070517463906384505809355795381169567800096684351704415562883442514762878870816012355448205932442633232843416752990921537096663295832819113495771964561251416536167366606816988774088484135105343837240324902380624151601840543109570264035392322105514923172677976250617322595504198248155441547200060395966279999998653358372391685414069185112232968057101298777233790791948564301251000408846945076476749609174011883943776242755176595276781371521779395006807128299756893185937459042238295451416576913165758999244567505157136966768583048369805628795943436410400160378303650854081768968896747743161113928665383428467039592760146141419000268366680273525827541710083341398006135102284639903949287255760922195953780947584763537684476532326705436970487111952467212139984585649688437949266992072020828497054061740560532539831270308551130041145156563612715103470588427144778044382457873094158646862359345894719821024747415345894652978252474097669265072154729787744293594349418980953416558857787801591267684913980434516560744749190719001271547345193937361314633298251362799535848067579431031413163557405748197006032008042478668831881073256753596198387987884721527654025187608222421266274138155572866985460362865789912497261625549942020847256843247051473567164337264130844234588038258247906335193638795611044717817263663594684501431089552007622398845815176042437540902644359008635633002789290386461418081970298749340616555076754168073624042872438255473787105305048956458166082978182988060856737354564223895063601727326097494016075755930377646832068822683999077128622553010756318215199548546653402840789365202613392540085392245393095573325577546271682576700101090954566949929303012620187060379407600231568646429249166848291179181975058759027584132803458879611285781982975312800243000937821238322839508122139846379905959652440494714999384532724354160988394172341182516779855955743718210267904900728173690040495001202921501500626936576887162670251400011545593479270994228119617285917729501651788255548087975518284525080548326008150139870805001402799855816152287624466527179340321015731666913446227324404879188297725)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2387028896198043255503705388742,11330128963470706646575293802655984861316921032,19797741476890780271250157168899785,93912542413597389298443740706123753974730310203083,28041933645486076704461,308310177638429583765124815,2367221851732320216593109104337,2297828300170289037179321857747,252573441607618231214372233678394144525,14273859983483984968069845238240573486512649998,10385831735697826784405859358652175,2357267556533577309176223479571,19554233678300153738670968645367572,383170292175554483747653374970550822780598038802741191,51629064436213521669626054511488099577213009801103114519885768,3179141251653378721865571809225,164844069377266410383554912953512507342,2476164204180808097877741123535,20690563686205420350712288594638800,395289707423371833919036928462506543802194946696826338281072884884500220271763367291640725808272588582406028241319918,418691412533584499079972684050949616366075041057767422288763605024475862241093997036439955068005342686175391958382591]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2108067580953402851314029621540085781617362823254490383870991448933955683508695902172186253106825466257248891270967810257417252361782439682660783883480266440779736714886450061048340492281946025562617087343355674061487182148673775492436300058149509724414941568916272155142636757972001758959597123310768152673422911736362228262491105463150643564046388193997084434776053524092243654866104114499350066882923463511282865739214007014531090988007214429104551580487688528360549081812308065672187177167921932270604667025474253295600198663285379373841718855429557502286107756785032609252506569574713639568067769163115294315111110195926408967141043407468149125310852168551221311808041339597909454206554117943738322094076548367174598670327130592427702063877106413126503409712803957384915160940440448641149710864124002803410164557441985343755756234862709428136556709616037517134816083548606393411202550934331948413807151008568158922607962312644123688547505846746045027586002079001809946526465520679197831863225052202583425409632073450607874673538154160466722683584914215448455823277931399171601580138718893749771235940063017575320515920052846869020423802418746816987309452784234007917214750879551352645055320583343286154132395268533737808020414561283831552858886667201928287783078014450289199587662485014690303299020208641241542083572359798439532382403447262397414396682584497986278479953484224358406364288076853616993168067890742279307211720421865033534338380951991342442476816210223323461368125578238995697578081633085465410256810751671998366771076316182428518549165409527493267234574489069643884419902183697491020321677503375153123640453042750156345252152826969258259957147438801174897891941431734343993343114584556448615854383566978703664730430162924195889304919619455840968141958799096325277708476579548568430570054876653342519857271913050803310367879727805440380744992168122789385967144311904823864508465079604110500383220544345459269305142858011773900195338188084879534221543651080881187436760622431427514536391324375571568393804971172208852036052788369292851805371478658153897394410872027210073034993670070872060519602067844234755378050491413765785329141393218733583186559410121999899783911358661663734660756953778424367492196596125060610228952714800839331333939235667992196625724365707453500368756210851147245777064112791343542395574748955032329551599619401696395730894555602680339816444619859541483237587176197348523473740310831259566639326154198256507050428618541717208438882599698239569082643247210930179747538364106364169646256486902530549685182301471267984200611347697947068720449339899046803695932562045395022766693993479685776532793650248610264365793079030896036967909999315739931960531186658948108306906004715081159713573520509282931379112285289303494121417589576382844816465435955088786568476452838752866012831107113425330128765705112080045067633972463361115585833785044895696)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51628966332553663426709606165429189658201677207756495985228049,199392961962955412395102782254962555154,37339579102378276305172,2505862679259589916954194655521,23041778053987071111786897221499221,2386991415808124235677608491350,25074475162940468714067116352928728107958323913060883341175704613352874727792605673821,252573766245130196340539482967005641056,166173297392874088971662289904080107874,769331547452189813132851123904468461319792082182650211,1350402616338358482909352967107745107065188,769331547452189813132851123904468461319792082182650213,20528274684314352480884928457849191,164843420340159092792231614479414868329,167502525319324692124102191981284440428,276877220794718876200483181,18499736590530773621099648954546543,23319422840687685450097,379619974628471217819826546,388082455365773622042769779,2476164204180808097878546823540,299849172856918228938275190,19797969280834093634738913020623223,175075022477890156709794954113551674500176468217697860973690870616688606543226410984323451,29856974723799896996555999982041469,29856974723799454148540266781784447,19229834001948184766542715505785218,1350399957476322504020524118605972898756998,2456364424043874131475924007303,299846662568260596524956041,19797890041791246993900453969017226,1219710258334838891068355997659837873011085,469073844055673703655160206,11061823020437265954893489584959065522203408783,28558900509164714061609924083759505,23041778061239887655308564011530643,22717170333585490824870647099406741,2971186667128732985183248464279,168167626332745424017838877923776149913,15416493386690197022371360354744735,15254224195458713541794656292780448,2545513030505658384005341821346,742348204885870213913144540709643251631116961268545958,90623673292894859757145427857108349882054595066281,287759176754980183470487979,1017791214406333026447228085247235521181757004785007024,257527913670269359289579953,5709682267798363366064926684111179056516446642,696982703006072392492839293779185393875386,23204007592448571530990749651614139,6964417075428641393206928157983529838569284669926546225605,226096285136198762739939782,769333376827175838649473422179242150099810477449066951,164839201074021764146867025400743475656,769331547452189813133662450002807119375991815145437642,769331547452189813133662450002807119375991815145437644,93912542413597389298443740706123753946143007881677,2832676409492885720763023702478,2525697521345030314090529438159,459410260233473144847776208,25962722369331634563323470496053713,769333376827213950274568567287150048055842835488750034,6302379022966574160625949658434335885921393933237177203156,299848582416939879289469397,299847400960540072492808662,299841498110558060865272279,299840317194642985911204312,304677644146914148392286681,30107896884559181429210,34535439787401395223003,34535655960183509006812,290170534095339424681736669,20122487770412662637298913585281502,299839726898788646740441567,299840317122580993826765280,299838546235149917709810145,299847400744367290379024866,299849171775922350664858083,299839727006927814355466724,305894834107862794666129893,769333376827045170220575781809272214250556678455867878,305894834107875988805663207,299841202746458109166107112,299841202674382922942134761,299839431786951846825179626,769333376827241172863922242364227118024437376945666539,299835004027876230550665708,769333376827208505756697832271734634062123927197366765,299838546235083947012143598,164839525701521400028544992068731550191,164834008044202372231298146041155697136,20122418506223100055376832897628657,166172485690399667443894345171471874546,20122487783712470182761680596253171,167502525477800362327216208232658156020,4040936119541457613852145629685,3882479794512928938665057729014,3931997396084344149661022697975,3852769233570079812067478747640,475144447610594098170444281,470308744332135581471619578,484815854167511131568093691,494487260724428164965743100,479980150889052614869268989,2169098254481609845396737538558,166172485670591416561054809473175435775]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 28643371987065620813925614745615596874393377285980447503839571106677851473216179932931964642492233334512387612988466483825799416705430110510175182986497315790846862699897252951602363267523313304543779287016784675973546157669345918569542209735686975525811496596815244671704938214235473865199881856518537873921624877269866863245176488539891245122494054077897102158298005641574913599864382825602634441173210315516642078433862739135653620016006353542158646211471903759206954828284722535607376216026218577778457680662911309529653343889295990731987450867981300775140883870538597593317694404121666217853431384117492579985131017077709781923998450723340858984022255779964281749383784529284198530339405560070670139518999959135080168049436682104863717794320389314660071644864839490609266589839313588721555405124454602247483016014339437802193111011622869252908872796815098873457428389655352564223374431756186764787044175625587882353506869275145798845516029026178523538808238100352772517023151758215131517683101475754889196805716694273315182260857844729504172815328885242105971412529091937916426844606557455735869271280293517658585076585820917700771934208030968129566283149753797132628035655924812246908840748152395744250307919846525910522847873685677800277959531609422732265304568855541952865303487365289346399920473138828300375283097609615618098918627676140024428776650110498196349930776939509693139884041790016114896002747698972396292934372087503441695389490480290653214398275402452989547445411373002659366064770808103532159981661390521950495622231962774304014095122496773311662574272324119583711386115551990131594878457905403760136001319031646089588311985017609297168383465843655498321762933785941666414079980838025712054821951344881288200572061347929370791455180264727258776682598604233899391053687116083526207190101392817465967253158190528808152127535359518081338766752809852685124309027081814776188151982085428342461086257720159806889655131665889701914017038593387412216310480708510330017142931464597298604654786959477704946978372767725832966469606315531704038688817886578053542473692714918307303969163748878779187611638539918403244700029544361629109042225333743748077540423109023802209029583337154556850131912934253019541732974882158939370800353568224839293229852288390606855255459161259498081512946604954860504158213561692412422384062254581404735276686066836458391573853643557112045590134225727033331263412751828282094935694533368889203157923854160423026623532003768329602293680669955554793641104828145339570987107583751368808712908448310128722964322823040537810148457890168515200361253834024480242002963905299585678224824968827197900921052541898419915722710162311046347259976866872505494148277120288660303876401432692016258746373729941422546493925823083005238069212109291272826378712598381886355980868899681897990369779294788345963066004200349619918394935536361102354157522972666673972246275441605990313501446745255252521925814761401855746987333808061051631060011283270251259104930329131506181755910731473242957136756455787645826420862268539830012493391790661645684417615179657610264717164887928872313462478126767639011140693437973006326931000498701923178592208992)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [37192905966481294408192,1372183347169914200111730673702864681875973,20122477881401967199058654446107143,2456349909554476281368231164425,1372183347169617019539012920670468958894602,1372160081785507831076795105491464125594123,20122418460279638833043662345484812,20122180774582727408453505613445645,164844068971183393200176360114198297104,20122418448189052255118296048089617,20122567011875427259031234740107794,20122537359343809086987606036986387,34977837320018503055892,19797741476888418943878138688879127,90623673292894859757145424228412375593706849745434,15416493386690197022331776322157083,304684285785520993182595612,20122002507590292728716257700231709,3763492480381300654498920675871,1399409925262618514887761053476207931865632,25962752094399687247816815367076392,20121338872583297283345928731900457,473935521791129020832954923,479980150889202166706485804,470308744332285133308836397,493278334904971884795148848,484815854167669480572205618,470308744332293930475731507,475144447610752447174556212,3892383315565406046970293697077,1350320193898254394585547051784330757782070,20121338877419590929672398174304823,164834008083821284321083779756828572216,20121338877421362069419418204781113,478771225123670312794044986,164834413870685619757751756731784280635,164834008083821290224798499079352662588,164834008044202371345097803776809056829,164834008143267802652230152592383490622,164834007925348036397314025186694150721,164834008153165277747029248094302157378,164834007925348034626426594110577195588,2416734624242149630103517411910,210377886208024209373018695,92451130218840630637493399833571052298086536100424,252573928623278292400632431446867753546,1742394604503705669748898067961323786779211,85080895838114635157125880259350739533,3070240008143606572307819838030,25962445012733952538744327611398735,16415341244740042831715561625286403323728443986,164834008083828545255762071887652272725,23041896886558697577210145881340502,166173621643986756337454722399994657369,4233205327930541787087577590393633774606017924900418131540609659222624,4233221793421677982875842095204304979888241753223270148812379834464868,305892030166734806952229480,164834008044202371345386069341628349034,696970071039894946382862043457019874261611,3922093875770259316426189224557,3109834742898240070094595471983,11285527438509498233835089965977350471379860080,51629088956142175746860692724883668186564128718429870774729330,164834008044154009590108887315650853491,3169280048465509030704834198133,3070233960267827496788071070327,83085512609118574784933910580807907966,20122567051774702195179239554824831,164834332741043577488221553512040249993,49820572291053548987153333323586388141915303548346026001480357,33059411797997385595560,164843095375902290705311921039786523306,270824178864266266725857964,291380788044465580995558061,3060849018913631434822646039175870130366006337043564860983362379487606299664595630,3783299521305050683868794796719,11062465540015364161118951458748815599273261744,297431321127621364546648754,2436561008569273250905637698228,85080734083975371739830841334800857781,299847549129044783361964729,36602484024541598988986,51629088956151675730538018833612773384927665513660833569094333,31879811257309774592702,422944491681361111253186573030883677790768372380691881565984045759,302267762221753456221338304,308310325320554326405626561,93912542413597389298443740710994685219699839384258,93912542413597389298443740706123753983526403226307,276876482852898336198146756,379611415068972046080719558,3486190280671449630952771205831,2258268626773776076794390756041,2505892905800091855576773016267,1862087913304042560185091046092,93912542413597389298443740710994685219699839384270,2505867515848834523959157996239,1257864355311836881521593858768,28383351379468329985748806482303234269783204017945427399836981968927374033,20284826341901213554203838450350802,10385237513598046985390305850473171,1350361401994602414145081955156525021313748,3464771155109312200103547501663274549294477845381168748904514363243221,253908023169185268706937721962045553366,164842852066229718428332432609404697303,11061850262967798321144946378524573875492010713,85079273245348761317871070309357370074,696982698705835094834100370023654982957787,21371462704820575770238641859564413391134822780480695919639998854576245915920387324636,93912542413597389298443740706123753983526403226333,291380788206617160766241502,73925231361390001768171830911834035215849565443302510873950951,84415065212564653396971846764115835625,109625290238385477457649492281969434623558860061421,2223465054442213534269454514924393173020655375743366114364390290923072095946717936,46773717306586240529583034647882011863333064162033,10304583255039596334212659381975799,10142323978210235342823097411910392,13381971624003563297959823989270695592199371517,23204037341696174039784774274169599,85080734004695224087031339010191211266,3070244839714706269717056502531,2080014540567569833150925644613477519571716,10385831735697826784416850179439367,1238076662218841188254977276681,14929656102436279525083733486222092,20122487770412662637254912718060301,499301269460948690666633999,6081322480735799884908350903472788061313133648666419837732,479160777402877334834305760142925125794601,3783299521305122719464814525227,23204007592448571512971953095621420,305895129976414305964145453,143608950566552842522834103287360293257862721223470,327655497617767687860402991,85080896363045946349223546603904482096,85080896402656397139494066352808704818,2456291878458515397782695328563,2456330566888990515667563985719,299846663649124513536064312,2416750341606096287780224252730,34535655960184314313531,164843420340162726801588826968784911167,280504588423245939216595777,36602484024541598989124,769331547452206147352862297737796626717482987511790412,298638475717465376837385056,28383378339417609219943001585238514654325162424833964193611767785876011912,2525689066096335495486969789325,3464767863698266994964231243941789506438578782765749176530252734577559,20122596762335202160391060562131870,28383324386603135018732282415555786475130718025941481370428154656773290917,232516193375105540227986277249969572231453605441314204078050798169123917314994,164844312360098635987203768365344373687,81850871814030353944750232668832822773970356550584,56248912850581614129034858341068788694349156054589579406228410,127827372112916952752840053546571591679243621574238522594112030297266180489271629893778407,4716004358291584908460686556030950586577282940991338573200125005336212378605876169398417983714998554476329983]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 189143356838520259537419404217134522820063028777021225656599661496443282641647986100277295041012479387183908924096393565593938885883854635293704987568972759210582948105698260857356339380411276578321717349000080429169011050658607732916921576515172857138244132356135450927738543760848742449671028439339173745668884500986350377220373149893398966597420312740635636412877805899739481853356263305361061056105523150490967012881090528048478833619719506788569567452706228438152773560951403742978753942969767067213265308729202635381404279052341547973598581336675637748828218430396855705785815287776315337526138212474962509850625228913738077413435637293142271199071551366664932067501828259212657081681696169076255853381623609478001485214135737836406901116407459045902344082075083933024255550115053115410547909740943106045382629769634063820816215887441276131671938779849613791134834168411653898635082278143192714508125890296059227024710434972100056979199695911485764692771036849390948021076735811096581325000058602765661841281874782516791185110349241944584536064930589729502058139055398246204772976526404426968214740299532424559800504490759602751516816234364396901141303223156494803416768104777497388478441281993683726329171028822301481493139611647020809543040302194435752142383995344994455492382671378058978441653217447755068399356545343808893382050562711003009080767290966380809459362796222694047276417541383034700095339924563102600042040430539494168889742889212908004749131792973514034894795953575339377935414287761155331589673561975770708411185067873732638667604497654409174450795899406650941041975155932578555615563322193433260334590933610326326634215024997493272276408702472388868795601745165056780296610503370897235287857453454211343368711367775878521412371268848036927455872381290331914870141722278072994078061228031953952962072681993661570071884155519776127900055832067485586686861691062940311055711850808444407799330442402496784742447096027082499832693983172717714765870850573684370463221824106468898531644148969902953282823044706600757507763417084931741788689409124356142379448887088481339927653437291944816830862678931276383497345802400878494266127031436334418304249301336137149269677073301741194940423337479373121721001900001341741116509351621386758610555757183259413159068014918238937342501391232594253829356706799592638686657174246093079289498301043715346422521135324994411269340238295114099805266153312447853805287576064080396983632069956568337789675377390365314684845818964285721192842956396703530839053026539960968226774273788282857971092535414306279767500786857667161138534454765785790979650229196528429525349583098589201381886872911370278814897742635351267548919043259042678842675527957816729282496666130214179092178775814267294076349741234432619780380819455638209765679640552351737290779320865157526856860604600594954314705449751475585912732323704427036519326438549730365663270274216861508212344627186423793968242655522199943483125292280215901999782804195194528328328024275656799569784007674538201603642173221277510771091567317543900098441869198827124648315644884003860586526352257857067667712097662983258977591607596457919125178260364749097772358764241254938879024646996315263430761826948169613147628340130600862551117755628246069414026706944655984746252449511849179719270772009622078791689886982669470303047103587954204889812441882846937794487602983989829941477637972233775331266986105702078558235829217677314575399147946518908060856010805609266743111287732468075606565763012441498407497144476106346788522669152622160685912894121201291980272837181609116810)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [422944491019293103486713200670102057752583174812975966747328298125,3464761270430049103763154539933054136799557670437364501753393505549457,299847400960540079474621587,51628966353509039724206115616225430964534184822233356395527316,2379065197484313676168660079444712805521003223857989025401021058410257490291506349,1350320194222772954289635714171373166869682,51629138010985723920639111705883271978985054419466469963119832,6302385009279733804421986339248275875760876977132307135852,23041728536385499426359923345767789,3464761270430049103763154539927606295696623435922477903560903054245233,3464761270430049103763154539927609618928921715616815249062772282932597,6302364056824833950706760424342571560867352785510837697910,310731423965091309408533879,20528254877272395623007671396613497,93912542413597389298443740706123753937343961906559,28383324417874351036458344242211545491289779085064509216567649355902533071,850146744309551061737957313753519138945503899589066194,4716002117453117150154581772686273776374771789713312490966956185571650131282493806604645461285834777273187839]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 590103187975818107595780767279255564109351249784671033330295976302257148359911708325842831208726110372442347428392629761870234900822458973889140965742829172423744374102263060929758412492585876934912594704666548279679185201498214791515721073949555179219285624963948877882194352005215394139215884829065525417009376909069261400100197423575763883964793047110637662385270690727807292776729760885974435528321294138808693218111842296594806413500557820485585000211602566662977742577565692131968429431286694975510125590773775721088185976015554850386774973179928124763544000479210192215251955681606732796516437783069069252841736901277103227210782649421689038772510321924760908495131513740154680740803477156718475486012381891777027727420173677606138612963193975042302238184808395531747708459309794628340839721011354932226893305847181732580489916002143874243306612651532830738406204348841820347332391632522615570277847108154031936941040619111854297963591737892679955775184469404160825504826010052862525526370227710093017278558943959188299004251376865919932434741424480638261803289602145784237999982635861734162231350891046631012686862515269024096000054224470249067667843823807681219862907398993176229165501438677490857585653627549007283047105625407744528396471763492176352319068648507963949158236842409424271358957080187780324009727667961757271889853879453382008780488983618876153149608743031062381472504939808855785273944109050600346062290356241703212100925118849698392679865609541334742414654016911678338640321994753896687122381364888431202147809540872636850709840829020735008906219988464184591011700604131993813298474990418818299334036635333465369012523111106865554885941020917347342865848605927939760954716166167003919842748012540536033728983642587183099637286821094194190365076678975510805923474557779579010447087886082284446801593635040239681336780779579176040435972595671096432386485980158009085025677212222320488657026775358362805630917451396330391286204546421618803079335720119047531343632072392332892827351734632450229132932110973580586583086642709239548181418445771970513662366157134988831849898758632409221401082267370027712192687071734312837806350473386054700103892874484361500281238800720851323462380079306125508484159460157127656018027369871743661108575333397738757971197135538198450439672916169373017443291154840201084965356245546552493271372223045269814565452115196680525686775595825386630168909637596968391170732159299678816739478985275593730521497838300282799189210989611412958376026879822826024020288848336711880859192921081178244817758082670151380518608697713207035979006099487584503330045552607826129182016476171959340003521509443057832482337224292471662609407936752002652585867956649345437852163797333392524593379421646461045923565348921459703687982191634128209854733183887820107568964913283323669891617308755238734049884045445710504)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1904772652152892512811117987687219104983697587564759256617968098616563983566290518,28477513313932414715351006578982508,232516192889757386817763426231349988374106352932048728574475065402951958707966,769331549905326230816325899279318615870217413031018241,960893487205592929708956492481047535275474060982533911,256944842139573298049906132369631429377758965761718222447339307725596156673820,299840317194642992893017885,2060143812332185978638172569375,11151722965989167678353349184129759329669365536,423142632894703492829921057,299848139496921534614486820,305894835044734688770670375,769331549905326230816325899279318615005513090436349802,90624119394929729387898592374388315437626812022643,20122259999118463997772233719955317,6302364056825904386476289894401921712148932777756461023137,51628966353519270235651097717858746350761496955730350702510029,6964402084071358834386203308361589706398703208610239234001,37635826024410271989715,5890280129714731805530707818789328338929230467200034416292162074732124089820073401848175713363140587125915647]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 128969724796648735611646718267510686669069980917216789524172649509583844285277551248696300731542772998174279948302754629419977136520341548108756756971748252360230684627037138112603773763813915582961279422942841568781238918189075318066096061851805110637294485288855957271690623149170208128762457754145335311835173313702631775483773727498902095095697148746804256548736852314863821366085534304325250980985396903803304001704369860128384247235629244284586960530123573321295635250040963765535495481010714935812857111918817180163483391629960300429232116815702344905998211561744843555944442696146396515364117038036895383247821363715862673428095039927615417470301812637206461996719269728640967283046645703265039351258636160794084536001283270837796157175099163366514739656385690278738313904997787474671828008005026124726919923585351946467155308872253542101459823263090922422264870050232571498565539617459526129938904249452973738379396116097635448269442744021375816509223913253411947310746743507636447387219227572642670189623322306085761035638317871162868598301338087445869695059267393862441651595082045771464924978914383743324850597466749724975503646714785087574289088801424267808351451013133286081851779765734964930585730141254370236687958400735812288476694204210840640588774362882749186935213213157154013851603763761444459418789798912353065649368571311204535578113455575444470053280486428342868883136270278895570751020287760587886039026580327265920478666089146601613117427718502575073708302114736759573970285425194820756694460338834504672232234974115738052808916140748879507978532986700130915073491734705562866825401342732777775481810697162723851073134077609618008200603798154434871989799260268892806959712861067973258285634853827415260943068777049079757302610495911570721982868704239777499527951484169298985748217352146636726629019355107633263898382724280034989052002003083306100996951037227127671507445465187379694537479401695208091171983724927884961542632271277056311483513603957846192399115501036743658294128002019858365893428252787935223736553944904573496739043492128146041064967256594211170473534690501209692423136949233350294277309767979058990034695411703326512361245991272532574805793358262185155975091865184457570662742372373408586244417343570590379481240250004784863095027491823104546873664126425044328933355343176699538187938290552173183701686776861252372827556805150325168049675518998349967185396151062811861622896045392951412441265555337317940236605471168015981387289377902487407099039372269969111916358295278704484579938764073314918825597502109694720191156771414076086309524183036016490119108017971504199553243107390634363808444469606071470013100473092914850443317752693703416776471762267978470489603131228289366689409074059758695733025271181445330994578460771175340066948301807735100117233862592969352154312)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93912542713052518410196032626869948120785071554842,256944842139573298049906132369631429377742350006102890123420636837963720999199,36602556090932803682592,422945496728716704083881217035463762518595458794017622121541189924,2416730997464690779610332053797,85078461948960988030855354577700208935,20122567013083910140591130497794347,164834008083824917740289235501844185388,28383324327362962258027761991131590377698123603963395431373118726814482733,43204940484966876809023267388385050928,1350320193898105826059631594426369776894257,168167463885271480817000286851589488953,422945496728827452293587072560342527160283388642536398102970941791,422945496728716703718282794789616017122896647297703867587043967418,2456351124088754757911952769467,305895277892651462166331837,29856974723799011426673701659525566,305894834972659502546698687,2456355960382347038982548505024,2525695108216388159634749997506,769333376827115948952895337009672596168902486243852740,3109815400085126236027799716293,3644650234838872595242509943239,1350402616338566452000101842344059309146569,2456349909554530397131527045579,374791651146524891262206412,3464761280273206722798289655123476613455986797147809309967420958360018,2456364423453596326719097946579,422944491019293103486757802182435924991343192719961952838663193045,4090256657201417734630576603607,164844069446614031029717131534423310808,37635826024410271990233,164842852343558510226137932552877130205,20121338893137988020197964874760671,51628966188878552671717920004242801948321940600598438882492906,25557103902333738253865460967064050,1727562683031774440597774198745749337449129660948619137019005054740426641719880319813922243071]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 569823904634547988654478959096833362210315170575022857792283627303853515598027568478603368881737877254083627003008573342817224977715271019426409286693292402755748157220223187309560973132848598413267047692656190175850943146845425723821280776199016485680082791147582183184437519140097065199209914337426027731334262490010274670947268860252856267295078362833789837238264679689131310194050109643335963857318548076174083940390814262134162816929249719598387381097295758867777267471927296756589167544227645761354858216856014652441677474899142371363084334092444750485516664919586026082735210289045783929596425378004327645306298623752068167827306890637900680521941859350340572793687614869919903330501861290955514944459117452599695649163769042838704942336958772261418467950072168075108058469451228607136597696824370683213859920752351114466699066621802251432042823491882094558511327777636840749920102074001346927363987773497402226761231203798470942446464085077563301506712037221600901441139436742458969270193073043789768970348416666029489966104008970627503404624248227063019884048988862137291559422848044657758976290059137925626321933057162646630214758467531134414639399132507882749357956899022439287336210233921831548597995265091686805646586191985507184748602536986706779842246579927163116722437269621012215739679266092173191711033648338371713141125454018214913631586913814366018737083047858547219543815704913127088066566815617620620929120133928288669368887626414670880012807738148329689434530358219250387982090729840223100855205884022316396563370734970485939093863387569895698541954782325431428651648391086960354991035109931373567956129174306200226048314170450810390153367933967908133779517820931587104603354628499256315956127426789862169947697201552951707570117103967701814774402580681527366536963802058188885627336234647193310469204593550023333333381220095840553412428343433712590753981065013382724745299612627270934272672108800670999025907239021112012357398192432725480887563798182407432813586372410457743127064583866856441513369334815814121977977523175455743687379824474171104049692575304809283215194927161374955255428570821010414265522568126755985912195604632509894327148144642873727961667151130799911135113572120544190625697559656762642733020342312431878544587964909188382991665853520515509804374447861784595601837858504641736922445631396857284080234525360909454273620361658946185376018570183725411285648325384954424558546528206472587719157815904986866352956417202924113769989819325904663568149154108012142229253798065527435460520589798803105972321293181463740668635434390342956637573892239080387315271866447537949085881238830831504031418252611486573443973618597520950433950676685636222591693516385612438887564116711911577089696172692784579133290228569798171552062206308545565854950954157173750369546945187061601400074666449182552670256773513958695046427324134229545688609323646933195443850736010074315558553)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422944491019293103487159231931555307605852893120497190901426078331,299840464858568597325202045,2456368043589344499583877399167,18256308061204515852244760405066374,299847549327240570762707594,15416493386689754228425211498807947,2693845784153945568554172957325,1388516899970704029640574628656962661532302,2456355959792105282818782544529,275667556979220712499298962,20122259995491243907122782262805139,57052381872717686827158549940336596652999305252653827436724885,264786191116534402437989017,164844069387189281776300272668378940062,310731276319030528831931039,1350403946783714837840839614503386565329568,164834008044202371345169872366500233889,16949916676395949994989298421843591132382937767,459410703171459715525690027,299847992121050355748848300,2456268905473381511297288782509,164841148116008190994278302956182586033,26861594224124881781427,164834008143261756547176369773590364853,25475914766627096899858909533487798,68302468801237255654344166876990786219262488191796903374635708,37340732164626544607934,299845039777292048387556033,164839201064118243389718016841515156162,2379065197484313676168660079444712803469296551974072288409266858462323474948735688,164834008083834589146684047140059693772,3070196483124643542324197966549,332936935110130181887898059759435943285173935449764256356548153026941471933146,28558900489821015503961362915050204,4209143639198070324804252517085,696973397761173752458366480077894745866974,2456291877425281563469916422879,8564509849893042432369527083070680216254628580,20122487834492077423458529595638503,2456291877425281563473674519272,299844449913789862729237226,310731423892980938812474091,2515794008705547690621793780460,299847992139132936864187117,2515794008705547567476491469550,2456362005749530962076341158639,310730538251126789031609072,310731128745075759459648241,20122507649997990758034321647878898,299839726898733669011571443,308312686647798784352338676,305894834972672670379295477,769333376826974384842034870414347493957677432735449847,310731571557058278267044600,310731571466935708184756985,305894834972606699681628922,299847992157079152767812347,299848877600807884965823228,299839727006927814357697277,299846811169088891589772032,299847992139194518105277185,299839726898788646742672130,164843338824251955628485027209036710659,20122378823224215687069120108970756,1372183342463483964769859096395952471982853,299847990157355568518677254,20122477883818047302263721399042823,164844069446610395396848264566447555337,20122141156872921713797380670243594,305894834972635286983951117,164844069377282132913400631768246665998,307103758846479370974970639,167501714102182008230728296583543571216,299847991850834378106618642,20122448220411558377188071065535251,164843095346183264920235977239050994452,6302376029811220906936774232359387155421509985484877513493,299847992121149311795348247,164840904796428467787931474203044758296,904023535136922785266403770382852008900953970764694300,6302385009278707970142853930583765232720317138104522556360,164843095821611486226231030697675998153,6302385009278707970142853930583765232719470406396042560461,15603897566436495464948678555133677953380546995098221700386784593273407008110613021662,824322312731684355823512496255188085900774728467881784832091818988120534064051016243114676491324654142461,146531953187871174075067034970058873184531764397055]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 282898449561396156748522525500712301297180839116720745927256878959046216230240159818393790485623770135669530289556567116156932638680863630060249807371841259298157897148167824951239923080132396977604650035851631304719971788470398028563519311651380627500984778091991361847252202720768909590280853100734067573668868349050721106112763360334026805255715017999343781153202605095159317851196405141319482590382112827635680450834024820838917865912464240425051085953716588571263203784902233205682122900131280236812578608273275397914440914033840813771649969249965446504554889266550392131708901449402210347080351227393741906826805430964930342714457586048826371282475335848522635096084485215573388403512078013509094362965782758241816080060453342989035849473337165446402551569005891211863071685594711909169177654809849560954498830877698534529188695257834662288156378411306984460625595233968472304736522386614835159259891542061973677035540654637538010333193113047249480767873428629444717084043685331932994078777050945308885104155610967792315333062603039706226990270535138685471301449953039644503369747296702709396800293015842493443846285310040902696612516473917820929656048945281212265992152177916761336506593547830861380019990777316562448995441027304352930707461321588035895752177749801684137001071785753973806982652650621752610277073653930855572813044347422826032670658072636917169926068268977149851251551183384806370058491742731057680121263179042078062720951328489900919592427161125996053950450036840731832285424686366220181685274567876099275496543222834674229497613555196889071179564646718981149510925939999957368919596409118464846026792793522231947518942520411737832674904195270803263194318488865231635217234068749032290277042238727320193357534814830937152766256280742342278862786737918089512398165729844652105543989223821317148208657394364992988350349848271038793978582090812576847517734714733136746652083935886669043435622527467195238896023679390276240229854994788986117356538124296623017536623210121498847426439842934840043546172629569649553918203124719707949266711290529599768771731554162045139153265227190098076401880882470006173537323399280949560716479111893489806325179058901786974431004646950551055197262914144227281518644196357904770586319822744519766965448658962178348831960742836737463112099574959294581238389546447232788644320827222090274086170121531545304568077334451068543941649072978223978743081300832491285538102667662297267505863954012902857841921153378527176535154550909184064452432489901858937553982385332027239261618758882096266457603732283437022643645892114389275583950756638804044815766034088660239314859249846611249758791941169965721705703159016006361769347187138395951028068781589510509702320618336866229162333464285260443819465300811035070105892064787795620739409088963057648624237842657270894480591715481246686255046092099067449020687418127576205917659483463420454322044142573655695309900797844920166255372984596789433217607913311397182085358124276712190572167709776427148957651860851873279381117859019487805774318608868534164361754537437786157408878358516761493994621608571911593808447361375819018032158291356060304019065236148102081218640292717129395233394982293913148919980111437843241373008404328)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11151723003212095236088098847119216923813627022,93912854928929815709655029542339758916754446665048,3464769509202971462668902467418477845593474237333571141554106339870058,20122418490502341385323868212446576,164844069218775028277343033766136530291,295011108070923909943051636,1350402616906662142195738105645356864521591,166173622059984180218889651375667168633,1350360741356452039267021851480476601435519,11062416554641947680674609987740927950620902794,379620269830417386161751436,51628966188878552671701565847028635858234761207650546265015704,2773092081736095763897082103194,45610204620862475556472629892466511796092218894950858723894682079615436204,353934872452848664491367885220452628121007,51628966266704245878141348761713425520800609606662237136537016,4745411404512780823666966439525020522562551008710740192881833261811131,299840317068515815852885436,34979134512859288061373,104508518465452480920612734015632680148686273725888,20122418455441721134520822077474243,5709671412661667801437751461716731398862980551,304685908990675565065717192,85080896254068533576425565927882868170,408121691170556149456781054762306155993675426631502696386970928605,20122428413371962954980349636789726,14006555826428095419675884380261888324557981151,169496691356134758675106585713642587616,927924932601594724861013979672417914229990131911116260,664274385007897570729283539275122165597671,20121893551939364500661924358702568,164843258080896777920692012650096641520,1350345450690151244911968732504129016874483,23041728536384761556603573106820597,166173621485529221497554595462996837882,1047162329793676308619947308013596759583626685738529275801492505891635905668737610053950817791]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 37058175413758019114222948251274300097604674156530705991933107266695275312386085447213302362223725654205819770979980314501778266581032810980865978337658352196609619892864969854163894314594139780424614462378501807085362584080847152428649604692289782392287331274037642944229115240689844270240743340986611258748931394519334629899131542731555292721281911406396502073860967758958484024393195826943358402032553566186930752131560396331133820562398238483579109096680296531556703075991477486147593338013239102538525570131480921264473817656045047604436689469288081380798463651597922967623646985786654598046541278135614811519837719541692167736934852235014812955379548427265311182429098530405225815146634627723497460436074605990104105312736572084431241153713505839230966496148245065096012656342344946476796824069791195708719662549631171722604478392991423763442909507038231469615118026597061961171900603504769423464845147978305383745797600683049014126190344589022738570884688264860805322159976243265182532163511210263894442969278233660342545674405398735673368413015641221485484039524976660607116296974544138936829719244897262758728550950117012322577773063470225632107055647712617216353011429021887781566222819891250219364631242129145899915235329866280107962530857925701261259715711884535047061096928962417454036558837033921147960050668548740101323809008150999350759477019894799813108966092501263230066634315744638255110092460022254703149569444416689232111560721678707656505267908132112248501941775907393392319464613337503762858514389760023708722862744160652033411117756226913580867748765272042161348452076991475448144422280991841880583066786730006777920821682064650762411412107769020406625716087572567718020645658072172976722143630473759685798643430598234801364797607708625425960874452669784204906661334956572691104714017791212167317443719189994540663985337478777297220643804601143212932963973149170214348698949963070117128728592090667338424140370280383580237758914827570215830197043091516799910090469563131836627585973235459176411418447871798462273324974886181380198289489834968458082370706526963092541788433485255784262040960478406041977585527132164785531387526409390960336736462744947780107629285333578869635659066532561186845172584754230289131050871504447826772054574273881843494628978284544786241562146890953914659456886561469298929548440954670865520312173509335625830489279753008354007597956049174129803271771410168424567073713949507337614671746377736983700114647191914279462308466536347838928010308760188079127705282173721432069479197917857641469067530122196405408803121631165714745385442484642033223128254775975038479688574243615447580190757529695653547091380734155338534097954961611069139406568636851419311985505742842563380895136204032529503762755717992173652523818885040900359204363758978721622675382990275645435368672359374159636653074641)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93912765725945698517172953955183199118261008451088,299839283294049409827259935,7601920252459564797704046951779475707466711388171927143971,93912810354699226385737973070584769152084907836973,769331547452189813132607418036671915314448769871693373,33507808469375222360948313726895680,742389130857131244749240977036404490347616559217165892,168167464033858141652967769934688699976,310731276319030530442806857,20122567011874984230893506677589579,20122418496551841216490193859135052,57052381872717687362441786200863788718277025177200912813410027,960893487205592929708956492466538654498595651132901106,20122418496551693066087846995576566,164843420369889004813470970221162153778,11463933400097337560845183191665497306804701030,43204940484966877989668929101764446055,20122259999118463997741447394379624,76737372938843234839611372281853842742683908145303274252388202,253902669563854347972013054315253974892,20528066689833652420308614611879789,769333742202383723549696308125029275104384664952817518,769331547452238817118623957802433436142874373955438447,769333742202383723549371779659388053357256905516304240,11463933400097337560841551100553513294642464625,93912542413597389298592293514233191326790970165106,769331548879491951683917254575719745795440123942193011,93912542413597389298414015641466261191655399802740,422944492147239756406944591736781123224745048170763492320105908085,93912542413597389298414025309477626352230758008694,93912542587828607383290674440256980601883012810615,51628966287665103520456139300669054514307796038885966454114169,422944491411641893868269998228386857776952529824486632904849278842,11463933400097337560841551100553513294642464635,51628966188878552671701562519496011196351685218037210775734140,232516193429036952094384973693219565341064354152137879963693968769163763566461,20122418498969545065631476967294863,28383324393189974307367137430413703727805432909820507640225207360227821474,422944491926560397426130368122370888772172175253019017415490455499,17354993791390934972409752839203151637626157160766210460610963229465927652229070343012217704575610618345506515740336177424265862454069231,15603897566437047618172598846034025892437586456618823427947935782171433751697672587263]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3005203075697427080498785591599283202594052449274945929689058788516882374380753046621679729633682682620616083372804893651955084731833553834924337965742066969629814011752979352211465683596353200726720226908135230899064610351478300697948725759091158098440947045860080994533132696874380706005126348066417776884177589822505162616340124137621255580180317066480031942813143738294354590676239666716749888071362320348693227001884054716788344470724531563832657672013831819408188772870602856271566891452062347530975211579058299197867219225242033574348628347802793551668262951896361292637072285377780758900501683768926231072582635397497641785045911302678933645825702360025437815919659095111097252780957025563867790676237269239403337253288682938212248912388037685504198591166928267630735251055670002166380812506744546258136964662305026651197569497194153361428160691376617895015636942187021753952842688584663001685832076016233431028923951294903890989563807981083741488636426619835302414386195428056197210588057417122689798325170219504565411621141982208663378587647819591113799332119612779198964057268820744520466747459271932826086155577008893784077138523910975900232121069402711632346728110907894749454149999269301208718272901965387477002174442647738770416958360753424727115170537130143438882715649458323000803151962713354795299606291556459219597647725366151501083698840671726659669742312959914233565218086857052361753411589596783523295662393899678393468883315622778328208905624475440196841014865649636966453354936379036598172385978386462668762760804456389877287907673716678077966564629029860047874719991196177417671788130224802437569638348150906465701967613194456665276714636576384228869080665711605579776494962319553232683660207886138006565328595619185590491868836726571988876556437020721669659086861347563261292612169465204731804968011689849985995593996372233349185264879176562287754023121184550156345828692469433748342958781219449913506844443382409382051064439486684131650202416908494722859896595952544514315890053384846473955756511229738328659599911220362345107095314371333302090664306631651484328999298360411965768489851326696985813757889536486774277868228295941317961158063782623877849306076986043490184295409358856700745169762569685382897576089051537750537173663030687651413067064968853226471941745647981302234307720715781741807337907108118742842066264430098826587326705309745308861928136524826755531731530498385159849721020055394898088306913558034664468918425329891083819114457333768071751947707186507193282569263547843706232688657006113897000304746212126808118220935682787129856817644097996236698969348002088440156134717297070833573740082191446950011745088867835082571565372698759287721523445654728234811996839206223650267082664401563318167277220474201721445463930888967236660562910283369125439230247640524763721463620139879566861310932985575034470858007599423333856578876439807778063937525591360078309943529203715453824180888313792232)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51628966188880379593485853423189053230887083653691320652712134,3464761278464984542311981329057500766794588334597814097916117459585226,769331547452189813134149198079199499504187309495863634,164839201123546619716101897336699373916,769331547452189813134149198079206583162004602090342888,769331547452189813134149198079199499504163120240052733,3464761270430147186478964461364728406052377437269733621215732282870271]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 26760565478947967816494674646682344104526631477348661973678926159627273452709340024612700114868096466315756658777634215486044654858620641260760759686517229275491521355479881208894744219345010391198361932901235602727741622414101609891872394085360779623692339292468158550911526840000826241357163848372544189995877570241026049057706382702620239248599518570416595803744760357150065759767230312966865325851433067320074090971316934434004038964112544923977300059943638437365534788988406311300127324092426967184271130009528214338068985269253286518715359497024216062854301234620960511589161240230178396477079527920362182311126225102364388270636223825238404828972278764177466899891441258838858671927797519903559605664834105713956224914070880267082300722161134938766120324810843713360860944417368622983795235150569439612966452594845106579742711455736018828169302458437913106751519112142417924013584579066102099047111830289952983301525501384393759560088790996500878761617972316060858976793821102776257492541317993806789084315063304264855565969742675685802603288928864345332509024197257607942290888041213597176253738220065188759766591972969151111509176745254122878218654978702251779503179874713289450455692896890275768457258112672946239158061283714945895308595536542277045762822806213951332312884502197890946766637643167763154238171784199378745616392751768186556164685825382375493431022571051076698092508227755190730581270720233280623771733213029346967543945595027710998097332346578247969447219434522773638613644900010309154993610415435200387034439891392307793356771065014958580485001194100574039361576316202380929123006472284512330561114086121096211499286788392873121564732922148433657014868752263679674893345103078944678191579547279840519028838450688332358311798518979289385433737404071413308450331488395172024222516056340291124705501775986977632692815468581339061422261556385642385952530352096961750107356758652856044092737598532532573784737396900598738286781705406641965736700859650535496793135650691342057488133228320785908474015062512659486642317274927988857977110538569673302901020353659491846826820033054781064223975487977687148658058307152546971574061127851287061545344714588613530928082706895584092632432971240743570002718521069021481811872628869958159584050183821844029958785668896160294807379089578240256938590662102881029173411129697638430829038825884671198414117003643499367165737724845540624253029519284753513073619287462430873422005177544952233270778207212337986853997339779269349006591541421215835682246345688314461068192632968475652375291084722097156616019749761452186090320548542433513105507621595160970862110630531081735125457892782278256190863443033464360427599629278704972892573674677077543169047785234936430739781379076643647132910526609804544097699357256368857021)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [11463933400097337560841551100553513295447771819,11463933400097337560841551100553555078768675610,20122567071119433031839618604485403,20122418506223100055339449504516892,20528254872438021176824551022807837,1238070617589743128306196073246,3169277632975053047279622998815,1361294311915390412815625049672625696820000,117296568262401480677362853084294269347972296526625,510158041735762751620712148159954912700911412972154750272946260772,37045530082090306784037,36602790306679791307558,36602790271495419218727,299841793258450047691672360,310730538034718711429483305,299848876591893816295312170,310731276318812825529633579,20284865974120490843942088462846764,310730538016849450333948717,3464761278264117295759804399861320409473242798848008375629844172426031,20122567051774258446498556462254896,93912542413597389298413986615734795295855173618481,769331547452189813132607378382696106243072603322043186,769331547452189813132607378356098262201784696742595379,769331547452189813132607378356098262201784696205593396,93912542413597389298413986620457197774534609914679,769331547452189813132607378356097081610163977183546169,93912542413597389298413986615734380916307990989626,470665932360053806608992887773921740436235836123750037062479727419,769331547452189813132607378394789792306369910237219644,769331547452189813132607378394789792234312316199291709,422944491019293103486579243755735835320038904615121601398534097726,510158041735762751620712148155298152555840843106468882185961917247,422944491019293103486579243752408302843924989221825498438049778496,64283824134396339360627666013939628654971655425954655580900161,51628966188878552671701567176256473186825753138709612555193154,3464761270430049103762056807833581068868471219482856696602928075131715,422944491019293103486579243755735835478495229053354466226916248388,628634369862889586655869929304749331529607789370221763337156217669,470665932360053806608992887773924093225487020422798937927357090630,526613087308974812042261839986193031748636065415884935535495269191,64283824134396339360627666013939579070878721174034896772844360,232516192889757386817689782635942096145392532667777461927879121768443527613257,17364507998735041957726549301445004752200428945611697740081709248770260229686322481994,93912542413597389298592293510837999620912344648523,20122418459070270183465090736212846,422944491828480680983791800374945999305343006545185190241180240785,769331547452189813132607418036678851578450860814814102,422944491019293103487426895319118329574737987235342002480112126908,422944491803960752329937475168121376202829805186944877327790558143,51628966296647491646784339734608537279376821254177721810865093,31585856044184049940405211826906122671820765844466890291097631745127664631,5567814854087359897854136368885698481910735847014685902818655969889279]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 17076168521250256829271992714522830888660088506842220376079697862570286933131264517583786251203209161048747129564990788475794785159917124336405480243963545441954804744882050779066975420609778017500609768991836858364509534398945009704252525064585276389164278231792257780385888072826432378076102877219484800028247794986394887662585847388472564825439784323952352427982190320461242401079572207765359044497248276690610493666778228128505202671668507001449430956944184828045071976414160030844856750706232881829821597898843491234167953661842303121411404881987014891192089662568626016353791462757268579527688329891695371462462584021718362025072805373175497743831356028300861557671142953745182046391692225661135427218155557446759671949991874881103569803860200666121441397645628789296131519019505536012609164647708639866515684519008491316061940221501998895840412823959645990720277146818908685455221672568497504269725289723430806844595049751294999240148827716604720351253905151096025864516207637545217553907296275618410864830193044726623850283498712349831650083888973857043621103117309012991491879308742764376817669660841757131264579140665025242475973128123235346191770248969200411196309722031938251576020058208075619097954154725184391120589343945440192875130909085955810053535838826242306427085555412949966420262260656284610943119893937077064876616952078383929988431893940431267517101658405513625100080586002540052544268401306718409108024635896479275062281372336795103863475900784295204691156150756329599803592379257905439751100441883624163200343229378033927497147234653591645167473300522050716544635123580730354597066363987822112654666503422795592050512205902826152426964248675856049991421554132771274716471782775222403093606854911456248711348695513933135463982644410396994167274513953633648475877165538423689072234464024885752582027550585238228654354015857200736898437220701275239699751455613661872158176645129913954993793335687080021934732436076579635589952509333112756207088897323687791160074523654705165160181340916976477584067050139084778036043626067981389127957770141296566749612885468365737303560360422305105953808061968423487256793618268223540141916442251699472239746067425975485756033760662010806005853264956034933782506042503619417526382914217870028268983449304856914108209577554315014307841397435955854328630291129053231392379390664105238081465311003256305416430683740735405511103596935028994741768581659284270676456271401184296259228405699943897360526035418091717346726686856271850883353928000705948387011264564859757336453013832083632264588331581034411344498166142557661589685237965907305105172701726228590708431831583228741140471063903868426517881465755242152111951465339774494326673824689395117221587637773478354883397942235924193413142015241956281746132284659618477040799393679674293874651202445658176804436154864292579874639362819553955561564176287821112129611918569325818120488820572942932886516312349325509063836592965467412879317496584940889371420111606810705054512053198296002657488635926)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [10225552603804585993210483869019891850528706189095130975340,2505890480716464216506864782537,16949938534229469114141662443431715510632238303,51628966188878552671701565182414628062256658028632010029583652,769331547452189813132607695344920238652167990004338039,93912542413597389298542775909267431091044371844494,42187652886261825237262504704154911365200655061597115625664069144463461776,166173622040179558917648272333622496693,3464761270430049103762057164846987964645481108478113285906026457681342,51628966350526115819181160691447583991291377258269142093319649,6302364050248611904054947792673120009356423660124685389307,28383391822682153046927956363333782549845590880869308487368958704714960383]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 29929190688295913066761603297769924174306413444805520993864652285642721170797700550200305077312162126824991971656237157697120617808411442548335257071565021641783668970900192588995047038796800372595395084986403728073841739993478665072883407866928776500851095543095884825339522862856007804305563445671362053355162165621770169422578902341538168463955861554523041319863092503492452457470261446951765710394654425855428353968342001966750151731251463359084810183982662173055208126633003421488409221625528810955536663402876742059729670662116621762557779171393122558348092240159393221832168032301594864407929840684279685898234813698046144864326624205707318949698456340800860898488251071417067479595708272118788847947865582876595448221547737372234814529101230358501363112662387080724668157044588972478796994424293797683865476431482405975598382208749674882265395501620906912038737217035086343669415473961789015454830979792130780821074221273648165871552652762290138544174192516150654036396088972798263090716747422439414307032252514524446401766367332170898259864323367494911635210550911575415729766474278089275450573636562281322686036088240142209974984393123453389268898768446516807005054372028841867958808227230291080644082064766645542291695638712675827517433470803602261533564311869370521944354136264186570398638315970933238676752183233496607782217117547971449593471223313966309162951441170220083706728974179670399785257744107000729643152665031178997449981488502602382118079779560667010400051986832511112395384175029166592226372776711479154722103016967641652582089938696474799674785004412432812534937700065115776023124807493577364161247636354137975199138989238987801217908197055918205866528189028718058086316067949530389989972134131244689559000169125695086287230585816560649175889343440576255409881592000277788625516694290406767919289796774886682666126465095363944474353397976606484028187135615191842322134304666474050323817689436997215217808651535344805638247742225808826376114432668724111171824441131814444476861257113190034386786483345264773297159598788817774873627495450454039053922213710211158626883498729793395184040987036738708880609001296292267895851271740790587688375047037722557833063958391431630714127367641161546713868058385230047481541614777102310012664765287582654076507463903279777030456288365899825360093282737647099992533539083780260335476197546179451635484465876147134082281045663662808927036881980933904556112136420020939806992767169889168534846849129715647271828700442353485260111991120986793830059333172750963128702744649806151969338464150971455761620919354532054589860969524336288361152239266311539786564109859577137961993946175018710061162656187622639860340458054499657170789451647529400764128118617882993322738544477470500002992009979898979104923018020655951074915311828998898193794839610639014261)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399405932629069526469915905829286290837329]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 338 s31 19968 (Replay.Compact.unpack 338 19968 2002522626039935000047522871967195345179629772338438419615124104780090076922496688815912340897873809216814909502508770641384159694025127627342837346995858105215717480581231559986991982687070647782011818293349867117379016557825134127940562529833604007828906695456819791266768716450434247333997489601119441219948890367174134862277355031057514533889983012361214789237820088957930823454135868100326245837744269477727114569048551499860190242596429010341694725596520916206648395008080714711594525876933702289202509567089280947397192992529602549624643530158136008598931591362747315235668627249084660361559679006409792491215494872884421801026853924092457312486141099355571827445471009983620257188276347447112682789878884396435646458097261120981805150516757458167242978518593916839520259402588959517770927571501163548069662478201987579398389397528075646481201814978091982422614096126523846209379189135110499598646438090726875353343855161960861660501321325078727103927173961534236603836611178682907393933373790363473489470506232132799780959330251589540011205281280140074927264620626949346913581410707849797373309459101593953630710007876680868702470559322532649246409476488084425699982628130082789505460794530134597903807185227438390120414912635999596417447528033626466976115017637551067180071350258665895696453177324162409673418849964225525162731545298962762026521384149221147118279386429063256492029704292266588843436676598603976043290702806714749434773940573609814585562242732259442134216266354716730456085882356390932567088969871586222293429938262755103084817985381180093368637263268838482018428983462636784444908613299384094945295673710062808646882639387600650444766996405771081208720887783990797770228281392944576900244658870321910862349648823715623900985852647586230913219034211397432056185835590779678538020452549298621)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886289222795912255374635370021352932067590549798912 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20305
  rw [show get s32 20305 = 232036491323215657241801590886289222795912255374635370021352932067590549798912 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (232036491323215657241801590886289222795912255374635370021352932067590549798912 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886289222795912255374635370021352932067590549798912 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886289222795912255374635370021352932067590549798912 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886289222795912255374635370021352932067590549798912 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
