import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432581) (leaf 92919001325701)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261243017))) (.fork (leaf 7379454313395251101828) (.fork (leaf 41232558546947) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112711552835717)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 96217938927759)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 97316511015053) (.fork (leaf 114910844559503) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 46731190509587) (leaf 99516071190675))) (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 119307280507029) (leaf 6789122479188201341064))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (leaf 85232590831888008332066826) (.fork (leaf 102815008776339) (leaf 120407194820755)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 8043618171440365453450)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 1302559)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 53328528777233))) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (leaf 106113677861009) (.fork (leaf 91820295217283) (leaf 94019318472835)))))) (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (leaf 24741763391523) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125906229436579))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 96218610196643) (leaf 127004935774371))) (.fork (leaf 127005338443943) (.fork (leaf 127005338427555) (leaf 6715398561535624495238)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 31338833158153)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 57728185999369))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 96218878664867))) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))) (.fork (.fork (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130304007577771) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524510351) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (leaf 26941189365801) (.fork (leaf 62125695688749) (leaf 62125695688745))))) (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (leaf 62125695639569) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (leaf 1482805) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460757) (leaf 6936804533563976614036))) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1515577) (.fork (leaf 94298575369917379513745432) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136901614182553) (.fork (leaf 1531963) (leaf 34638576050203))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (leaf 68723570745373) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 1564735))) (.fork (leaf 69823216705583) (.fork (leaf 106115691405471) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 1581121) (leaf 106115691421873))) (.fork (leaf 141300197744829) (.fork (leaf 141300197744817) (leaf 141300197728433)))) (.fork (.fork (leaf 141300197728417) (.fork (leaf 141300197630113) (leaf 7121298999747529801888))) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 125908377215173) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 8412670170696942895236) (.fork (leaf 70) (leaf 198))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57730333745223))) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62128917192721) (leaf 123709085556937))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 8855446076609906933904) (leaf 63227757764691))) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605361361107)))) (.fork (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (leaf 8043744303020015894674) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 117112149942421) (leaf 119311307415701))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 119311441748167))) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 136903762043033)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (leaf 1810525) (.fork (leaf 51133398294557) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 122610245099679) (leaf 9371954918371161194702))) (.fork (leaf 1843297) (.fork (leaf 53332690018385) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 141302345490641) (.fork (leaf 141302345474265) (leaf 141302345441489))) (.fork (leaf 8302034753247350751392) (.fork (leaf 63228831637603) (leaf 63228697403427)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (leaf 133606435250403) (.fork (leaf 133606435217571) (leaf 1876069)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 128108608643271) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 131407546245323)))) (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 138004750229707))) (.fork (leaf 131407411765419) (.fork (leaf 138004481532075) (leaf 1941613)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 132507192058031) (leaf 131407411994799))) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762365821102) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419314385))) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253)))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 69826975260759) (leaf 136905775538407))) (.fork (leaf 136905775538391) (.fork (leaf 9372063017957162926262) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956185305))) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026)))) (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 9482770506747171700960) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3457297)))) (.fork (.fork (leaf 3358995) (.fork (leaf 3162395) (leaf 3244315))) (.fork (leaf 3473693) (.fork (leaf 3522845) (leaf 3391789)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3178809)) (.fork (leaf 3309881) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3522875) (.fork (leaf 3547567) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3457357))) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3318163) (leaf 3391845))) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3375473)))))) (.fork (.fork (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3473785) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (leaf 3408255) (.fork (leaf 67) (leaf 195)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138823) (leaf 10470088732)) (.fork (leaf 11275395112) (.fork (leaf 11543830572) (leaf 11678048302)))) (.fork (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))) (.fork (leaf 12483354682) (.fork (leaf 15033491552) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16644104312) (.fork (leaf 17046757502) (leaf 10470121500))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12483387450))) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (.fork (leaf 100065222246416) (leaf 102264245534736))) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 94568469331996) (.fork (leaf 100066027552796) (leaf 102265050841116))) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476))))) (.fork (.fork (.fork (leaf 131951865233436) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (leaf 139648446742556) (.fork (leaf 94569274638376) (leaf 100066832859176)))) (.fork (.fork (leaf 102265856147496) (.fork (leaf 13892911144) (leaf 125355600674856))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 100067235512366))) (.fork (leaf 102266258800686) (.fork (leaf 102266795671606) (leaf 12214460470))))) (.fork (.fork (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 17046683727) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 7 1 [6, 5, 23] (by decide)),⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.upC 19 0 [27, 3, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),⟨(m.upC 31 1 [23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨(m.bitC 13 3 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 4 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 37 3 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,340889143185429,393666775060502,367281180872728,376077273894937,376077810765850,393669996810267,499224186818588,57720213535,62015180832,53959954465,62015639588,57718050853,459649822396457,477242008440874,512426380529707,442056560644140,477244156055597,459649820430382,512430675628079,477242006474800,512426378563633,398961164933269543421546547,58794086452,63089053749,55033827382,63089512503,63086891064,459650896138299,521224621297724,486039175204925,521223547293758,450852653797439,521227842523200,25503961155,29798928453,32174977212080062009414,208931102888007,477245766996040,490440443531337,543217001664586,477245765029963,543218612277324,490439904563277,543216462696526,208931637792847,490441517404240,486042931925073,490440978436178,481642737930323,512434434576468,525629111111765,543221297156182,512434432610391,525628574109784,525630184984666,552018464051291,521231599505500,552019000922205,525629646016606,552017925083231,31947657312,33021399137,31410196578,31409672291,31408623716,33021464677,33020809321,33020285034,22281818220,66311589997,67385331822,65773604976,65772556401,67385397362,66311000179,66310475892,66309427317,67384742006,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,274910391472253,266113224183934,266113223659647,274909317206144,274909316681857,257312835670146,547622564827267,547622563254405,538822175264902,538817880297607,279308438048904,279307900129417,547623101763722,547623101239435,279309511921804,274910926442637,279308972953742,552017925607567,552013630640272,30507002302834934255472677865918611,379611858025047785011482773,3723878398533908715133967536279,35421856273850892062876,2416744297419774144179768430752,295012731564574974149791906,27451673835331179581605,295005647204103767823323304,23909610725211147210923,36780085421,38390698159,40538181809,44833149107,3490025653,7248122039,37853958329,38390829243,41612054717,45907022015,129756063436992,129756062912705,411265941475522,398071264547011,398071264022724,411265404080325,31289353326164871090374,33650536567599693697223,33650680682787769553096,33945864629959086248138,191337842970827,200133935993036,186939257491661,481643276636366,481643813507279,472846644646096,481642737668305,226526510551250,222127925072083,508035851194580,516831944216789,503637265715414,516832481087703,516831405248728,110874169562,2079954478262363281442927644893,110876397792,20203726429766389912307142815322342,295012141304800008190693607,114094936296,473913975381508598435877098,2476177510334555939557612818667,2297839181240535331792960917740,2367220645020199975997378334957,295012731600610359648588015,2169130895921137032381904654576,2060145022143449308805405741297,2139382855178826834701491671282,2436553755900015486631912182003,1911606725867492890238977347830,2337464144601039569515252420856,301056917940763964056211709,251485055297462513474867456,278084965896596592349352199,2228553225847193157073919119625,2387025268239992790898769662219,126291426936989628764777006963582243086,102286266640,113023684881,3819501137640591635,2198811231504886504404969623830,113022505239,27747218134252147839257,2228552016921391556843253535003,2466236504464184582819367489823,470287788290532664729211169,470277161668759962972721443,67797605706495997883648211980384342311,233349544833789593105207593,233350873089538246833541418,461828407236833154376339757,10304702164991478401066422056653104,111948763441,10304702166201142054406405964435767,3773395998924588214412358717754,37192671763905632932156,111950074173,3793203041324257920268678074687,3525797111177821447951515521344,1911609144309572040648746340673,284125610047548079492993347,295012731672674566863458628,3723878399419406515654096589125,2357267556681259363553881133382,1881880445346907620353327534407,34536232493505190302027,297430878405763610013012300,1822452069906183584195434549581,1733320387077744297390018793806,36602664210315653419344,24339961175909654795021939850645842,29856974740725743986936139547644243,3793203039553154298817187156308,99062550870,301058836456188620449812824,70456386216624323759461067773664432476,461828554846790351815905630,3367340786149004507199608328543,3783298311641415349487571767648,30992789678531565930457468298039650,30830520495764186554687255288385892,479948568225676996370370918,479958604479581744309408104,70457359891139638563532955323616924011,696982703006230821012279327862065770959212,461828407164757958756634994,114097164659,29856974740725743986936139279012213,253228318989209752806616308309103350141,2416716485631858346873209000318,233350430241601706659713407,227305210955793596409876865,276871759909884336914338179,3723878398533908723922275438981,116242878854,25475914766626949163759140548284807,24340010752750214684828251816759688,2416692306967892101700038824330,3763492480676610742045980365195,455246670926223,3773381488715303467134850044306,30506011840789780536692826153062803,3367345621852282965716307153300,3763492480381300654490599133590,3654553756924295329479977210263,2476177510334501825987165655448,114094018969,302259497341767517918794138,461828554846790343225610651,2416716485041508486718147039644,23041728506159402222755220095013277,2387025268239722568324058223007,34831632655246777520545,25475944477188039748974511996178850,489630011036498777707057573,3723878399124258614864468775336,32470161148251430588842,454574999821002989960434092,37192743713720954687922,696981374102783361978372380764608531009972,2456363213788789816722162225599,3733767409819642805337719968194,36749391385007697301957,37487062844420294119878,85080409535713575534448343484636205511,35420667275173707649481,36601258895891119215051,26861378024972473799117,20122527447360128641001240997892561,257528946796050265823351254,3773371812585659403318149386711,23909772878986988360152,32321614270791040504282,3763492480381300700669818606043,304684727102000548824912349,156867403239209395441178988403123950046,3763492480676610709047746138591,37486702611429177889249,27451565702741574980067,459410703171527897864081893,295012731564574974148907495,249915471938316951766028972818897244648,3773396000105323967916474634729,85080734133505069652937873131429990892,270826835159379685299524078,10385831803405642649062245852811764,1911609144309572045044376441333,304684728561435138729611766,2466254643221815541284275425783,282920816586825331551965688,2515784337298990773605037183481,2377115705658083175946608382458,2515784337298990668049773433339,301058983453612274676863484,278084522940498861035819517,2377115705658155273133265457662,2387030109256474003178350383615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 634675462650886910532268796750392446144941995125493740981203783183731835556370415450652397232673991683682370672232902907003333454810009047802990965660558560124627820399562782520296966714910241844134865409186910020353889702062665239227988695639808628025603203903480239800701388350804287281441687550357695093720731298090022798616167200558141980381330559772111459185533962910333291533080195578653051054015411428092620079059054315476451684332521586456656239194743030029806888029039485927277259546156597586137478808803163972722516385645652741995275110849252197187822054147175212185971723162755526477014310814504261346190774822483886484701441556478048804581971576578161853648835034246702238352390394833183072895307585128609349827818387365562992206224799951823721056447186468971200633319363026581561618896868934479693667963151664105838031173622573683049869563764440225100736607504584600471827046431191623835183194447540266818020751723251299623327452321631406336124089150934572213648933191639299454817020804076202173374330724394998604332473941048301177600081406391947436935236486910796753201424571309141706000818902172702373308121164419666697212872139122018101317649881394493884409862707424469980069858751073565824085549009812466362779131159613649166432058653714566128916807748092440850721153406022289808351856294997934973689097724344097239686741947726850383043906146832308990103700555066772898985351127428378693971181855243470833438949941304237005966865991023772856464856267404306802059528290539771044446997601358137911156774403498706757800009695363619410932392681737662884966107541253360781325955266560815156894252165056810435534480246790522937652866269869436978675894292104035724572303258823650866415881186344649475540908216439766686085099638060052455022297123125483615729145539030725094740549910852436145841908992899425262921908129012308070926177782925537458621537837424284232339421464545893067435882262316004321156738351701195533740637378683344616069047752828483916692427922592069765884148140175188296752856077283731951069774503215373577462779740092009385006708749643780747391042795176587510035720358542018355390550413416646924338121203523358748620856226927593555163697506668137896210489246450689011889045144318348993755830231667390489644255697638262534399281918362991168056881255359495780144707494635357938865890315067257216841406152585037176394113349401851873177593757308136974708941843500078936069239475804881063784168349999862310094037958672676126560241885397914854152537318007339699360619565066234095865795646431036555028012908784082486718288776942610823302547793741989884554909970485843053119531994875833647117887892075688405271087842042557193968516701255529702117160482587201348612402935531744263740575882901456202551472767311579754571609578240200911568867213619174507017211154823936979908079047217108394344980974053698678655242053350277301975326577296842458898198246452955304197249272211049159406180353780432375098312113291640022731524087232143572651317438570716095665469861746968207082617937538804433760003174141383871759546623609219314747095147063613467638471953724921733316796639809147893108076622578058455560908464828721519337683014714354633454061536591431887239472106976007363082035009678212036038331397748805773654006843577403685209584806383007601445488600571482332607061899072251664918685033174932480465685633153885998557791858465979753347091428329951095614116115981929520548434873137456719621038740804514893239833109296540410466824995805033800969355641174584486302085674795068169780031245928076238080103603387213369437833094328239356596242102349100128653727591156090618424077798039895242585477675461772434096591242636927081885131973265310550432706009122801751877279341105984837676550670224837048791177097910975717205103557385654307786631230808680353190878218834898902692545624817375640066303084398293361835423592844487288331159869976998058664184723112511191775757618137222726650521092870749428169312548465270570851394101930680363974545122858304654872632743346717510858469577719318265636153414214736398282902935841458159349866144757605971714875956397468115644533832542286849308584302907156166374713160270574378758685432549138706410298855076134981829550702352059458356294174569805903198382712842500642613158786106370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2466258271770738340771894333952,2515764992124405432542895477249,2218641246004390518373517824514,2278072040624486938961631711747,2387030107042288224993598444038,30108185147923100733961,32174472685761461817866,34535655966782998516235,33945288098829449794061,26861594246142497985038,34535439789602838221327,34535655966783267246608,27451890065298370400785,34535655962384952005138,29517817253581004345875,25385530408289024741908,30107896891158669955605,31436639013189729227286,285340291935891636538872344,340930363327552033328271897,1257898213499540007081870234141,1257898213499503969488221245982,3763491271455481050856539722271,3723878398533908730530352501280,3109856503562975099229216084513,30911660032861337989466484223644194,454574852247050402700890660,10385831787687244639828752843969067,4090253029095270880087980479021,4209126711137056274081923863087,113023029808,104430670385,475123491568991181428036147,282920816586825333967884853,282920816586825330209788470,282920816586825338262852151,282920816586825332357272120,282920816586825332894143033,282920816586825340410335802,282920816586825330746659387,30255578934535570723392,34682797512225863111233,26861594193359493861956,36602663928806581244486,2416677798529620899475105157704,1802651074201737337725053768268,24795342688717003559505,2060145022143449308805405610578,2476148492572930182314990342739,3819512132756705877,4576066273292423767,34240472021809630515802,2317670402009041363447322448475,20447046011897116604632826269274717,220051213280179667255104094,30831778316589461103425851427263073,37192960029468036305511,167502525477800362327216208234809528938,155537688445777277236316439441303081580,302259940045597691345867375,302267467019820483630142072,220050179325580278501151353,3773396000105323967916475683467,27156778182317086839475,20852832871399654295611243299312309,208703562655710747403531915383343485626,20852832871399654295545258106131194,478748793378407555699512074,2545499734240176183113789084470,156867889997223168094252719378936828730,2129510768264001333967905723198,1802648656350098108466704290623,2476109802223759500195002422080,26714110365535969743716,2337456890013122228009368130406,2069142770024421090915986617416159221912424,3733781919438559667073521161065,264782796933714012697236331,2238410805652363463629657445229,295012731564508993519981422,411048357058066173695497073,2099788120866915185882015339382,10081102089497745888994292011682977041264350103,6302382017585480976104611277608788608902991114225348514712,218840368692951995351569306,34388838702500582396838,304684285551311819914482599,10170294133399294109311005329425288599973434281,24339961177118137820708011818652587,84416120135610193865603353880189965228,3763492480381300674281539539889,29856974723800044570495395517993906,244588337076039802588686110220977738675,549962108708018707482251286044621739856820,32026574447605503366069,122302606976214152304122268360259015606,156866754083251370564109610313664566199,2030447759089666167742744630201,2307797108824745428883355669435,4107742508908417980,18662045389796671400375771056509885,85080896432399607344587011642351162303,275661947511497510402855872,144902403789428975968465208993814090691,15173045020098098819350955460072390,36455018197933184127944,34831632655242214118346,32764840562511371801548,29518339723916216669134,158197361104602996403881832455363662804,3109856503562993133419739550677,28042438110221288936407,27156489916752268071897,2476166622032429292946103636955,17363723544839014147705009826632668,14929656121781454110424799922885599,3763492480381156550297638573024,285334978570979689565918178,291386101679666079012164580,2297859734160186512993977930725,461828554846816746537980903,29856974740725743986936139279143912,2357324384901914691888170341353,304684728399169200084915180,19311171596153290128352630305919983,2287990063768852693607158780913,291386101481408735602807795,29856964820279730287453196325000181,24339961175909212001093382643946486,301058541308287839143498744,2278043023158189261682402890745,2515764992124459475738423923706,14767198750363305992649798048420859,3763488853161210035830299431933,90989360939896913759536333277945310136443049022463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 46831039517400532945396630968326202604246222576229897554179114784767931440095406076276441501692423999052729009664047863099745773202490102184521866462634101944259879320911691025110781647468077040863752274750309468338913531285057310759059981666326585829291281857728846007857985470553347234998989520678594293057856042559825225456597764600146419208627609998194366572996758427235037719807076330479368985513557342184975354619618577997761914443594036160373226496014245418059345301633626356603769400744726673933861165648046805510841341222066297539014198610419362802193847638261783747753241655398154421796203691759548853666309466112680566349729338451563021614064993008962945452011064258712958380129524080193587921117788070553341679083835102294560946333497903178415460013307329602498106050581143011501027266774355006702669607934552964362280548228171814747253170413338651391147061091379311391689535264143122908941403371967761525771528613290515564716764770465011377313853742185147843681319735816242100725429316969971351766703116381174275447245798549538922954873369741037519864177504980047055228877894921881235992587700243482235295221315841282050030346086389464316153360056320025912279939632194692676246261888590607353154368892793557424359640415198667023181969263762029470211105368422808843785484515891500130886954251539356798810003167075167930226752839512338106132812532319008174383840457251788251148967721198794288862112362192491572520424227362030578221705919157272070998812758187313174818317494461611936634095014783104482722546418971043448908087191458393837274722732092894817233599757917888941276344265988610057880768219378570933750448572695469443525992627240646646959637149131371574734282943705670826316069417942769523737419701303375833945886094478196651287874297758193693427776224037448054202580991165956591890336217558380989906881424569544252699667818510393038613083404517471325081013351540218759100327814021251169257346411589468787803493945742159861428127344569821076447351014538809658961316632473057459004490022354256312949180406196348324908054822070042187541544682666922940819713497483943493055535602919512815335933329560026837860099118246386008098041496486545421940785787757456941255814187087508974633051541593381152657105354681520050871041976469404663735710789631645749891876666949994944603650836779393706065914916152283401371210495242502906922439156571746965592100422105483195593182738328973511420986644100488190414509800195850570811367926076571367744396057172362627592440417031819344609608178983412818692392777980027256250054897222604767726667643990382834595523784618362627330557885557941985355146684970623710874641076784454795599871772990796378564135009258422556659175210420760756901228960117332551477303940105474049397285961511051195725234185186912160605491275005080580266091988327632898125618648126951676679215581698856425218133756416382493193942981594761815991450549366568752083623172306378123575851894917824323803707468846632414815399724183250250917718413075379712030884042757375889871006536726595758782578606487264900937671386530785620430895867836389683183036580325926367266162607618873430277310454338116200273340741217800488147730089393502768353937916879138991973441458439339991856526302327849621926904965794190720027673117738391079874366180327165187115045242534765883031091686868277725798163976156840146095289911873161540535846595032728583035436699470655389038295921281158852297933978331434669741829953388539516124816257125184452471582092175492086)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [165508926764074114058513318303053321219,20040902584573217726409714872488968,2278081712621339666353735013392,261155133526676654541411350,222466703393909317098968088,20203587747834056051599560899499033,2387033729982806295956517426204,30831778246471320627713809648096288,274454203490631046900323362,36602664199304428950570,276872497851704879334331437,276871169560019785146930223,229723357652873638582654008,32617194543530491057209,2515764992124333304572865614906,1802636566058884298466207142972,1802636566206458246636898227261,1355848464654430051047491001437534964880446,2466258269556552562587142394951,165508034338014074766343396832508056651,302267762492004611255800908,285334093019179959473771597,295005647204103770776638542,36749301299813494133842,257528356446190115056555091,10142403270453787094221273487938650,34387757689040325973083,2416692306082340262380816700509,33059375901157869917279,270830672082147016887112801,33060384775652712027234,287758586387072645086876773,2297850062753611581562071127145,2268149173217337386396398392426,243021246520722781740602479,253908023169185270478725872963636597875,33797912333214169732214,33797822254624552359034,276871759909884328860095611,1911606725867474862646596965504,3882326258719940343936451810434,37192960029470452225157,155537363570656988810633606312436110470,26861720371111921390728,3549205980934083721,281713661888828962607142027,37045295993893917234321,1802636564730628653166572016786,459410703171512495842432147,302264220284781502705276052,295004614078322860752016533,769333742381040158215894931348729816104991355880281239,233347625940143951204357272,499298908349725261288805529,2456363213789078203247221773467,1881896165367509749794790806685,3783298311641415384663353431198,10304702164991035805239073043879072,29856964834787577992600490628912289,10304702164991478743359784409109666,10304702164991035931339861804749987,70456386216586847059251190246918001829,249922448552422045979533735536020296870,37045548195469024040104,211586961295173613380834473,19797493857452180447151076344534189,2268126203183844676891448120494,2436538037502888989452999103666,249913362567718171992340805548128900277,32174472685761461982392,696982703574088819461061451322748981089586,696982703574088819461061451322750323266867,84416120135606566349464066121175831860,11463955200101974867303380994819289037244405050,2139382856949714265776266057020,162184314905402554967696391214505006399,220049293773888312896591168,253902993706008952314042989545632240962,2515784337299044816800565630275,430393531643407235837728070,156867889997223168094252725978422515016,2337464144601003531920529036617,1822466577016127052733388952907,144236167198785152926213627305126466894,285340734711847580704871759,36602663981590121452881,1306833179064180500348644995539117239113044,3763488851832612035582506210646,276871169560024181851690327,165508034357877941549583518699970303320,295005647258153567937762649,160191284663678515975019082395018630491,1355837825962190206199009939042497847825756,290175846847588086878770525,1230603282409392808715123536582394655741278,20203696714369596246749858442810721,3773394791769709966293831423335,19960089892662723320120210279306602,84416120086088964778120943507185505644,10385851605610567035968202602878318,11106936357996330567418567292854286210001737074,1911606725424771032469948110195,257529684737870812538508660,233350430349677100989060470,1911609144309427916661892879737,3763488853161210035821708481914,2981070844629559877958497604987,1911609144309518004047871513980,1257898213499792219662293144958,459410260377623521054332288,126291426917164452625350996674257556865,11107110618461406980922778351016052035765867908,220051213172135061398164872,275668145617477685215925641,3783299521305122741461758973323,28042221911050895463821,10705642750403578650400452228308561683906499982,3852689434724879246971749143951,3852689442399733719911641060752,3892303523656865888708413035921,3931917597239143584565293094290,1260184907753951328654289676143836692424472673690785172,990972708859989429932058085208844562208149,56377825827973983311263,295006385145924310243317152,19797543379889602768805378557416867,162181475368055625882215790753596773796,295005647258153567938287013,218841106670827722264286631,19797543379889455050746396897711528,227304768017763045266855337,5082249454301451153112008179795406708015580283408435214685626721047990,67968033801139283621440098515767463929682359391676,1911606726310214734813867054526,748375075385331686491380591558042893770419061015647684,1383056430633753804628823930685582946801094,6228807255615748338992417467839758602729732900709310600655,1355847134776961345892054018805027539981784,411052931922660649335395801,1822439979614915722181572040154,154873641998784673253445407607472461275,31879288760580645819869,296219591114641966700991967,10527204125030692258811785823924259755285747171,3763492480381300654490329716202,2416677798529620899475105617388,233350725497602075847038445,1023690334131888251684409828345129894581748,162180582872692704464125499089056634358,1001912262649067040732400818823764259837434,1792741509553738363145053378047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4800405177885881054686712198599565862989103556362069083223178147062000782739041539145780635247474145518982072319236641665453686622695543531037564687155169150846274207056601426981126170273254113728021087657357322401380207806022427429682131174864470464710883574647462178427599229229440327325756038517672160801331687500475332672874210937370612441045681777492368659336623689278656439326650589921212656522131648763860235054811823143851207611982893672183930416385275025445384163116871196724907466080870026239006439528972831518091806846424264806101857745851759006778557278695308143263073382107278799740079028493836064056062204582290160361297529234117913033937289287515734173951178508303841872381824760235096853472531914756876921370275412999516188173521908380412478603756534124504392121833346796771322523808197303454818169432902932792840561671634492001964980199299647173134866203829779104260154207819027223528498856932252748160116072722493205119167139864438865590971016636451843882267699254471317650573360985769768966404590614213425163972495715592987608757791385513409090612627100433093663245345727580465030644313348299789849516808813723892112068159624103360559445627418982970307645668651386239151910763823468666643574190191294262826224076538877827855667469514201309496521064151007645854894341081026544423529118309722640992270253118254281502017214429755625283047533082154296745895582809175398382344660877756716383964498039956722499715778100867244417451718970213726593645329660689432380778933066001626870584600581466634468153546437894449774956405901235381478913488725970034577516532783805153819936515804471939334569832380699030341800401762865342651604066974898199794989535561357850392137952123440535091466766712215218780100062923148344630125366503519926910985129247095545691549755844364093653819365574592825591010191437683712478721166227459864099588841032281086938197646551393001109115979317390636851044470888300977194269773678083132429026641975592159604611540075431988608253986209397662336925965502268008132953951148633623671420063615824379034661324500319779156452843774838293789950328261819170997039823876333182590641705563462131725623025996393356372983743227275588351267310274856396961516207168042231759582203682476168078143606262823199019186058313373274543575498820496175867158629107212346995007421351412135762584491387155425821777527102872579840676128933417414379873403877289283002596396750318106335085747051660521313299171997266396487653787273379999927501584695968571229153567867370111336774475692253263916164179357566893319710729396337646182267620889147963838730683038215598694088426764208477040292762929739956434745733182141931548086990562767640560203509999165196682372035487027932507677332892909691827370722570400835544314805590010300170123246737838966303005900671936714739815538971424072310607813123506621355344090394390596474194669420218912608596082637751551422453742801227887606132423779746587841896275149259756690444570984974355936222905177825753566377369958005439888135398167758320596278926937807601304618228223027761278538033031192499871731382999091272323748949323600606844347062108498162462502078007292955016912151069575931523124269075573824793925221551799645653849915507246480172417187824603370609270281271143693276379352458727383103833607015831573711748573061267390720940741338907739358711513137783648066824361073446267736436549198139928100683034117928833036959910682934963094809318965103694150256641934728098755566048249115006490501673517293792797796185545448955987682953909825940651684313558461971083525195440301175051155357202644255783687342313649675919105369702095189001218942346759895814162895487528)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [144901268014102835470890397018098177536,29856974723800044570495393638946306,29856945013239101721368796059964933,1822452069758609631605758137862,3931917597977373708051632231945,1034579368331855534931004816516127762617872,1339498958034477301999706242413053505902238,51026389038004210393025883896543451027576054763783467707340450,17525982824085045970497349838444196,1034583358044301740790659934639593640105665,85080734143402544896157597950016788170,1241473706849006494244895249482318752290513,20203617472902108736125902931039956,67798417171256920748978227516539082454,2327598104086667964950643414743,259945322245334287285589720,4107749086650341089,1802640193869360825875165812450,2069085621334546745573624548785059595687652,3783299521305122723869572929254,307100217017585012958992110,84045845298562191024634068487064453479494938466033,19797771191084108605591832894936818,1911609144309518004047603078899,459410260377588336681719549,310729504440712970249115398,128285755787734116832628062958007293705,256315297474860923352913734,769333742381029245253157101253659405716837845725550474,27747164064665387046796,26714002272551601182605,34831578539479455078286,295004613916182279050860431,2416692306082250199184358774672,15416433952269241792575318232864657,30994017786378045936772819428775826,1355827191975905247057176412669874427074451,1285059097293785676124485574209504362043284,1355841817297328231272485987768518452123541,140908553385004486398664453036908517271,85080896432375420562882314982115383192,85080896432375420562882314983457560473,14767386941431188432074290709075867,1257898212762012445133373872029,155537363788557408267164521002075625375,295005499630151183516178336,290169058193567382631028645,140910825034691974669940311129026598822,1383067061293505698023880963361788974012380,2268149173217337386396398950370,252571494337873805696006012978543302631,10705577402894659144319129603292022846936258541,37488107906035926079470,6302382017583473653136427498670504752688504115469366269937,297428074212398826846361587,10705648194920556731583320207294074860261283828,4468072241212069878,249914985616113687513409904506408998904,286550102550648480237819897,2476177510334555939558418126842,2060145019782139935793348876283,37488252056408374024189,299846662153944840078628862,279822615521274294653745563362716751871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 129755360711385432861949288875318675728031897651701852262054778532279442756049097036720140379779773810062456446420400920863770423468049634708487784827017587534895475325267736924512744856384760739493482146435362492262563149756173913732158923558793988016562730851198809734856733710188398115027476208596970349380600704763490179909782948171767115509112948920111096804459738302008609580990364523746750915945922418113203784471669422392052321523104841572527109512580541927956710625873926637510644783472862206613188644934423883199172555624147030410037960815535113530460502505700329987409635140553708225968852855131230963905273769998859542637008522504014200129242690615920675752379766686898224243948247477498548696160455859018777923735098420615893973254291969017053779880732103600443943332114038570076630550795343490306917370749645347698827599689601463408441533645392214613571610787888858728177183716239518353674673511410007070964817385750313929561156243251354236076305127919525607030389043566832613672150879722831665874811209866887236365970081440627333184273929098013600145771722266732513670148248027265086213548873637714779085035365006905880793148439518366323991309891780151001529021171259817949523737848227582072528523255723684706781741681506295128434417588115969430730017477733487749348155844889385806522166283472433375016930136445813762802835519617904568771555656622660547768839454003515859182854165513006781425714500066260394373150145962109334754093852476079241798236813820230819017206179964165392780702426510326964603786693138515190141180503426720060821606641362356874424235917050188675115314235351063700807861978028947715609330675592791822151701848974286298243903925353311879946857805550909261947017269912615998940566227381345973283762973302638823835033513402195694117028657991086353572250515069081111298429227000053362233507075302420281772042809393039933459135957752079909230223297992114246779470132893062692960454453837387414375058151635259381965935253455877042047122303078661662332581824639479209833501147753870941168212765128165857754593086961528795829212513047784138312609281383315854148101960318681935961377448340379361322061073855590321858793481000818513568699089100198385076860047616203293545472072598349421033210812817072057180489873984630508660330887096634893096351668564805808395607851330731060173001024610978042196875068269572502622540002270478051495061489862760232794921749745004254743332473763157884074125501457198590503241986548299392422915628823692956161069999026016113985971533243142605813420595704824129530095538637842032897341058593149033327760060159974130394889313769267463357259753299638270397687155120402263440390380569181615178624347061505457264891063516563561392360688563082692012531396092170807784213830248197067703265249893057505356609821509898080609438948151534718190854515196498378535526591749924178003278832308376373435972287761597499623535666117935630246483906559594769349388887292856084007433238060468343659754760128232347929397711210620104035583300979472472108100031530303838283935474887114676021586677774761621079992466098482494627057178949984467452087959238148035980387936883937143327388705437236287390112090751610652434)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [155536227834967902260285081408400726110,2003734126596846772955166462402733783947374,11463966107082294280437831728015195992875538544,36749859820935689574515,14006403423132898435764934128416279280176994424,19311151792740029461037665420941435,162184396084563407291973786858939947136,270826244863569326593742979,1355839158841326757920426203356973359634564,745380825645460569129637954330824948585276735936469160,147561995675193791893482961208871524627,422945697694195640435084096134744708740215943161536333267521444121,577178715886418113692707796806582042564890,276871759909884330202274083,6302382017585971652417919437746286747665312761786010376522,1001911596980225380468667250389038479317331,2159197151871067814095174736221,167502200929480525285523491353893476776,75534425541414666474730559010630528828150398504162117535078866,25385530366486105659863,168831428380554890646234972795497257440,51629113488060991263879564214120218869892361611312855951022565,11107110618461406951252111960214208200952191462,295005647204103772118817255,11107099725436439614746487136127689676589570541,295005056854223827994548719,51629113488064279642563558745686177160765973248107081799244272,1295949461046277224433956486710608801765873,46937011521693007270912308095088284570740471396086902139420768500533729791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26044892815830739273301720356279926837790597794750165965453263623130764051792293015765493614100929310218696408627653980803436871584122364789338822575457150130879720879238163712713462233275365184497679247032173177933075378792920794033001108390836602296287074197846920386694665267201697255906908642011306785636326695421447972950133425894586421376400551615695743723949503945628311802889221838604997982224692589061156832867177790371640377153509688218805246823520697894622037964797781348890074976410588847985648888145664004735029582592771666886822789043902442319779486208312037728758776260097884701141862557427994362180002647647244654701601342396054130734541808456960399341263062634218196498552298788630548733094666947646472023801067100511626066706194021763698578007969559048379964783391337091674650059651340450418569864430570504589968814894807320442433695979022253147631271809388459536244598353515447138940311190235759351220492243559125560847635696418761967316132544603606137011923053475524625663757517441460914118457696156067707901705213410113261747173426660309782206711123085719439574420334766154781156221826383631638454934380969533312982416156897031703356081227585247808864712551168384408054896966516734832579855876974505408671112171027199402507665677390251139173272258695392262107270806449809863716263034242081321272237878775799621405151107138682535230167098313224515331003890579620768609136735505171499425857263599178700795845876730608736301587839157143811061043528680188028406099990476415284067034335926871165912632317686171182340914785034732351266392465982539976541353258060074840071285099685231931059704014273843676751634064823067050426510639698548695503076366061831619577301677051292104956602641100697990724791565396625671029725777792900129863544291025994018940429495435143517952955588653679897335258497357064195919923240717813467057797440833610603278334209315387625147360713571365527436623824652490776877053531658993123506946654015547871752024357042220217250034791101945759098324685765380897479894002177458290296721764307302381979987591152474086018952388107407278624182160633900021604105011395991460428140262659477996275915741031880184847465995257645207963943158015354186179055207433686069037659771368038000407635713935770024265587104149336436223156216618801935079147687923183702748326017715359943767308737061714985641032181575974396432891343304644946331457822428494400280252763154836446127068674447274731168868057822317867170798018849267314017635351258126496386750999246283608329191088504415375076279309827373718597893016357217437453511360521779449887781527003354578180560819442199321337726887065650761432829121021461374567209078146321743535342463027973438399696259852642532724359058810639528417520138800962696542394367163712301149619563443390126852392788609881136761764603529980254503468756775066123672168541880130913681324074258210283359077037652025163903558611668126208314286684028897025355234715888565008199086334124177189829525260056)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4463147870441187327870461570717005872919499749368900295219,28383405305945089690513701436364429814578177565027993835012375149522131531,666507487540638410916098074712930155917864349782154082969188506217,550807091397005477889806295318773311709993561709288116,1383072381612913844063028620911969246714562,199392962369014254456686341409119443654,51629113488060991264048351578948328703639493871208593756986055,70455412472758985807693058785398692552,295006385127916516320352969,769333742381034689771027836252149415459989390108596946,17525824338744469515425761043159763,1219692975449909734762021542517753649109718,696982703574019445251131924333493733595863,1911605516498951404646633872088,2069085621009077348776968584234575009323738,11463938871868195332195227341925791542269385438,93912587238344256161343302385056084320889295543009,147559724025512351499067132704340122339,24339961226686310106265242282007268,6081624808428453136154192464262178445004385474464329636584,11463966107086756984995919310567024353373264618,1274160090313868611150802400347235722926828,10214906550055105641757138561948351749762521838,10348711021246289380599099021500634565887859441,2003742102289756029907115161750462042675955,1355839157542965338779605496516355955563275,15603942084883703676138254625167662709380448106520295387106093099445964299775948561167,232516856266315339383748590385508255164572131673654020517722862390838644382541,11107056167299712870584207720556897205453790058,6302367044866180304581187974545415255555784420957026458491,51629113488060989301375875118330385863273190593114238957067133,2139382854588531024342248758173,3464771155511071374770232713392752508451604590734103548837187930495921,92815345869614392789193015986718584400389024193459,760352447749114425203158548546612160020503091960552375,1904778086533655260240306774283933440820179885445883195008224528920334514005941247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 22770144452601694247921338414654133615504804823685190590377537696397266962492255128033775401968994616750848982358410744238557597393611652083051494645854157815558264648933249219722041326184510405269200405693979001558036719489260022639975070775474761520335958915131293414865429199600837852887377913401163159441589297075192138912730370680163774367479198110165855628643118640856905873761006605510678935466789713785377343894598608987521763598637731720241227727454125998227499767116611206332255892232621626466219895606437290092555143857202130760887597464555511092930647802791658427183760618199478827545043351663628057069595874241780425757909932114425504136551387488310046803958834348536044442922520742146254972666473147891616690371555787003988235290455619838971959370526512294506920088870637114944759145048480960461376277555810946218054745322630415848693971946680843197215051345204986740486005185625113104635920650292960153222761782020674789480361077928215022551432557301725837313300631520090342917777655659034498984919149483273508925905515410667539333058428628207987200441407608531562028219805127411740468427882458277742113434394956048961741688356393237757073174516744002095667420594547074333756088883438929730149887498141481831027378343943321566603542685306030113147373314191748609685152873703351491711183208501955507812130130790427734482975352458522566597770621421091126734925212953833151473930397380644981377015549762476570082023750869282246604603635199011605429385792187551760242841124752878935832263868647077907517484893540737414937158699272853934590556308083993613401331049361247668716611888402845210845158000013276175553315759264857068158296337228833230728105477807856005421347492860778957660191330396680029490839955752636409997530040754735288949104046528386217247556036959502435402318661984750465867542909229253621658827918448314674165355628373365495041853968970644971880458913988299316040924962235428780168349067813585228799753680560224227355585940562597087222499338901059243701416172106184712041917238023346584419284755358464388487941186826210088975821004048634990078106015074358393029718401861171751585934139782062996795219945601280919251901728620400258570920943197814682269440426032509595234338864033506690040552221342219467957998074255475015008248159461900657119957652780215510423897257757880589178664433200883674783060963546038951841008271316062453555005804109145946457394408132596309309668524036058122623836194984234768656179088641446157013137287441941295200538605868579857288598164983093474137484433365386660660399016154340504424166278227093704386818382428427536324157084790546168480505427985045863306061537917920749382696982382197082306946999004802772863491149228539413495306703877199678397319539815880676692478272302819341478611785157240727639263942776270031948335657938970046955902053970371780270940104865604601233193203653169483509493887877279085159939125874357315320031839308759967669084800068819718389152319986963465120)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1383073043468622904102542397448981231377426,307094609261429806153407539,151546921076557315087465407751392009268,16994409312328728294485027244633861645435149370,93912810332908528129551256739508636894537679838278,316485544797269705602513071717654889570391586499191900271603601724325604943940840484663443266224615031010539259763807,90989450219106941139921713008859161571034369039456,220047522958400467917773921,264781025523790604961160292,92815345738940645356956929810717656588003187563633,422945697694222578466505285692002624913103571777883933432407071958,769333742381100023985476656437134383384616289605197081,19797969284462789194645507846348060,2074530135472763695220169458952015261146414,1633476334599445428892840872560892434619697,82217585556684957195050692623353396080319391276342,1361291651836667374627295466815746541362493,28052094508187434487049346232651501598273023600944584953197964058611621202,760353545392065352017306969420409033668638506156236124,422945697694219582388148757339690998164447321792307225897882819972,422945697694054944959142017579890718541047724312418020764264635861,232516856266307108647085895837316840026305859912423112407143778033498926554615,3424327943697541035258346009687258693159894686898380545163809277779453,51026364565953619069992363064962820586350375342986968497036799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 88558736403526531859097025052088557344766120391785346674916369500199428372543972865923057586388556256966672492205855894434605377640770623681312691956759372488361772691132157318744689519348238303051112948497565425852050640790175079074132379337270355247929093876146223231389711118557380504702526127281019324318838020251175865933371755307396163634599024690960793132783033928201756476575611114403064747162740997896720433262779623471616929381260931473278144495034286930089616660026897520918563409912688329313021862040125713204852332094887212922784393660923161472735407725652743348367050348921091444975198394461576124419456309565216877145908152183174959280619994515167270793274524684511558954576724067620124312413610017039390743207260522331597703273766726033042717908671617783932725289000311810693292320301017046313733068147015690387783108633132675775249850562031763567066151445339177357995924064967631230316440336779572532496873992968030998533912861509071415969941113312086280660119646752046454310947351587254925738984539213475760296019577875261323376340555776733912899449190248216627142619293778091316980635379504205773609053261093119538462516923265469415290618716973058309482773459962791516940913923122010282597412943992693405256645906358999506678963318071404960846774715127182543424078901927427228862127276509374132783568497212203159535665003803040197412246282283921545075013066139240918084305304774642249345848290523589110994989990911438930096111893954240844661309770782394516990569539689776956378884715531390828765245737695930839110950410758092779898441885818660780289371544242357336069606959249612379770066007885578036317361582640331128531166366533621063508283002943268141595842737775398088139234935345504166037656923715118609984635327302728995293201322815729829029986324296932530276495504969013870772660705692122967679715777712933807640236220661828639187371876191983184831639646968404806463842952604385704578304870095102602856370497237753524409807319760159525897800745219294071008058669930763741403910616000165604751200332113733357079515344633260470579090650187138506683102050118758210610577203404116486618414251951025041782160404799333328677319485038000149767414941447853281112720135162570680440384942016215051811275347862145446792443476289985961565849983018236213155536633043808229593040968317652752189239950888958330500012685307626115501834416310694061447383322188279530651425119516422816708991084546186864808775344892309826501595370777133687293665081786243227498626168951148739958896354480799162559082420420705419973730392059499362891524004490185932471737780987753614272461189750829483072772691138611625958391483874419854788677942083413867234859746144218347238363956870936146602037609479912221463356601038772674879807570541486048885519721778583737246586502354167204749703641966426534226986728558222280342392225599221650135448746067913641750920350428654)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8118386016348164241512014476646252132573716128,422945697694219582753524188451817519850186628263450532789769412313,28383405305946495736875289772847656823309655829893619065050952431262441251,10527198656584283690707195909627604761879191417,706468342945730067173620928496758202501084765021216658,168832077992080900807816756089006530453,27451854001304628010903,418007978230172629789881193353656696251190222881894699020405448613,15416493386689754300513593473179560,422945697694219586774214863061072370681597468646629979576621277113,769333742380795128990873501896497390380646834867216343,626973798446719183546816089285587349012563138159452113372996378597,769333742380795123673880260372655206404174215231774700,229802316310574116288771527972665150415011102568022462815803121723167840346099,568964071055405104184755913154207388304900114839834465253319186825230309798341792991844912861089166467071]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 315743202521016539597202611339918494362596280365888794453333646927329898677495800871311923418817740303438498249600850944001192236854744896591202587033609120004565137101583976910619903237711702319453918932635956521925931295528524250240510596581646975320973166429432088785468203891638930343424349418715086907129363514835107078281380748653974353409375209189722210426368119459152535793205406796486966281586786354399749754373356784628927626387776595862812622663477993400949783743933019581766323624882270614087396475978658364796825310714918851689074035257150096693908695235829667916513477311587072856731717963519180644515730890830452805212677657997408970644920363630377949262266904950362873622171390600895609575174256953101697599614931597047023829388092322706846107526040721306957457724799760460570002389224407745931375512736246479997329652771868712896382066483399852234226046265279016578766135133125328564996183607771505912799983748748085365091846359545533058471009843141957405090531041220628166902523137943419925908574931300327073867893930588409108952887993348068006785460278173391957340828461416159943576847393279633206396585259516522829137278012283763086252242186231137673430100533388503415667672044461154905974032154926545051237026671512196420512990952350694713090898077821642191389476523528946200910389056076728826447130191347229691719367081113204385992032128354680411882627273571399009724118946745797402853516007809963526946631794057452589256692923334570320866100881939802342838050868381205368122287749399732030714912128367096897548430530411309178735695980288071641512059031127059474034871389738267016000277748481238907400923442373886915035892639333298352299987345059367422413274044021426175742072092828962964515238434681605929732193378577449198147651490093237273773872283384230738611438044280596534449489459458711271201331303674478094739910860696466547076579999549984368560935242414525195460396830079482208099330278259173950794016819022207450245906269725802583346202365346309031631348875276080123077262191208584096586498684317044968935137814435605834835789311969682105726218605066179004360569349817133036743702269670536755804508228829784002527472365509744475926126701220365648140028363890636136995323631950964186184732174196375698171534957720540409423736913333545005851046814866909385239290926299190188293437295807558544992592638553396180179787891380400051584153845165715390625212560944077862051872127604527274119611826866873311023336851600085203711524680225632011519726381365384141923494601953701079560143170871034417695775236610757738104505678917104049248758512285991959985918231441662461708368242850389256323753762262765530535143059240772769756433758170157124128506768938488108290173056318398289576511207343204513274169985133479063701084699244628104870387484832555606061303344057206573382586390429744)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [168831428420178650098380066081845190677,11107018045038359850236281985588959457018847278,24340010752750362258767647353643058,6302367044866180271912750386116622488294683903442992963635,83085918475215905487503445102160289846,229723357652880235920859194,84415146381855834886761147115072168006,11463966107082294280437829661925809919037743175,93912810349218154745346712680197207115119663161533,229723357364614671102091456,180783526831121752049679355474384134337,170825919708464541815421418639158649033,152212265389765236520901994019947225299,3464771155510556315588007830153975660087700207079182645568065603576026,28383405305946495859486916991150751352577142719786680353774323437008658697,51629113488063914623966152519597933485907710393133116574572921,575683852361658837752585733745249220748246111666094024952124084528288714411795012251338490668691767370113,3464771155511046818935042417514703839931714040046047867578291839639941,575683852361666983906833823745632454842671145625856152894961754969218308654207682031520868881622376030719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1095448411598422851213074245370321675801948961711859272328874274266526407568419235464254122752638932554028151759787340976273823854470461795521077025099376521711868422038818672847172875814045766713591236231090886648799704288018131735241363012983780109527056834664987659434641584372678957081576202595215390995352441818943957989542951259147556047663099102902738527432127867579064918394834222949391611049860396661374577988463135111063772841541225675145989112672622594430649137977333367951497100806651495007091826808253082180242556085875558081529060448271457757687624973089396774607578649367074192947956970345449691464528063293272457938518925186185443371101290927627275812423458737895965405525921379853392124570760695404078882361404259818700245681067223771821948239230454939914628585340699925024917089893916311887955323757846921083679339468695146115482653238058978473309348657925173745153048817484419688717941406450660978683225032694469182986381485120679432014656449886233373137957937403329263903191843744408311136872068437674082840630409662806434119248602546582634032645073894675354060121566820771236813362221181417747699051106745151554602839851803708663851579911617558976839719381300079869131345880231635035517605174540370804027846723732730264924751729786874256705863217239344150239481390518404664700374245127709814517998631535046313571950445969655951781479408776537189817550039254771463019065829737121793851261267444821384377539109730747075603099963196764421066138110217813477787456886408413155409375844457565276828638995936745635062582901607762765786738144775057109841508668982794681794460869829261431541284605045010790637277008578802875419140448113332323397557700538296760980948063446221104028586754705568484013081593854806549967150683613828309676411869077891640554253152559630713926004799045323883296383641774624434074295802500679508082312745162788405685811093652677216844217616433574929133121247591775209371039512113858610516139070600491767073036593925563980920640648409468556437810946584323636524927071058968641582576358267706573638815179038386101415443475755114660497972286306294732418693345284224121565147706401378485119426244339056197540124523278149585834242720499457014723635886151331298788143471597418979791861036895334844403974990972676368098887786305748293866056565266082784255422241978049529789756119375906089695433209655005408048474544219272675335190033240452084592198342208221117304497592155294791222459124402974730417019424506995776243766174754728875068715708845875248239850899102137434538849409540238275681725468325781281190908598899795853160234208794646713525693337676221775963054463932208468062605750154004651378132107297990470070020660548667581217497577485509595495295580685468212973368438315536418126155972528402912292637063544775475467069290884413062773263751101993392944050945944410436849589189087667914965236354457379193094157518280695082635184279617386096037587086757806122479010648)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1399409925180944126030008503653052968543100]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 381 s9 8704 (Replay.Compact.unpack 381 8704 9317018819504253535033361641480993439378552942838519187356400747778208766060176274650902883739247723305035772075397268554931215210936010354010412729397118645754016799286431523245338934034420496192831079800852682745961278051757017710072834717405516391659853872639036524201121367278909846344615182938322712886916442100020611759326721429610578976373965204789176163508748773528982449453623286429064539559641292879873695635735536055431471981005557653274667822076249603476094954193389862068280257379780813909817020790249402205424157255333595097050835944660112847197823919108852177224123937511806591217439792474841587209721000513357465670728977901574260243373626712224891840562406478274040262481505892931935349886751989191581639873691917187288729004616808307747308100163319992260282293952453098377685903796233025970733285623901957165643505140974500738086943611774090012218859010180262505102707352831863811515798459243220067168180036905994618615236560106674990006383013456912029315943363467530486589649035322457928851407634027659827228934501490524631664510682000597207915483279119428803347295312601241413813576035991176051498552922082096367668201958238960355408522241673182767875975078203807662982687688577230914258211796838570966207492877293357043814323704309212778868900345218463539353306280368198964734436951793587456857662776250313297725732835229243228712274757256026472545459647722404528295034685072922957202056781795298972632681877285642371564562544211948969057615222070257829584785419339790061354273703786525444641438734832645856179622315208064203686647934161481844613291753397894487457268632212532460303598064837991538663793556299820875189458512068611488443509696868400776068905759605663089834785469462835995637881209590644720783646383448714964795181643182281786910440130119925784559373039920467530734938506200676108620629780201325713740299589140275951465907032113309946133727595381776009644508741437892307515997602223833440041616590864760938088707430012519188859279443204862169802600962592889325177858668064553315917661593651944521120685155524543286151206980864784238085)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 267769206361293701929571301277442856424048849038410078034710609516006316441600 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 9084
  rw [show get s10 9084 = 267769206361293701929571301277442856424048849038410078034710609516006316441600 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 127 = false := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (267769206361293701929571301277442856424048849038410078034710609516006316441600 : Nat).testBit i → i=54 ∨ i=153 ∨ i=156 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=254 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (267769206361293701929571301277442856424048849038410078034710609516006316441600 : Nat) < 2^k := lt_of_lt_of_le (show (267769206361293701929571301277442856424048849038410078034710609516006316441600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (267769206361293701929571301277442856424048849038410078034710609516006316441600 : Nat).testBit i.val → i.val=54 ∨ i.val=153 ∨ i.val=156 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=254 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
