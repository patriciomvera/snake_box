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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341569134595) (.fork (leaf 37934023614467) (leaf 78582687194285503361908741)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 40134925950981))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 44531361898505)) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845))) (.fork (.fork (leaf 97316511015053) (leaf 114908697059465)) (.fork (leaf 114910844559503) (.fork (leaf 114910844559497) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 30238650343447) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 101715094462601))) (.fork (.fork (leaf 119307280490633) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043618171440365453450)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 88521357615255) (leaf 87421577519247)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 95119098552483) (leaf 99517145063587)))))) (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (.fork (leaf 56628540153895) (leaf 30239724199971)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (leaf 1384489)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 31339370061863) (leaf 57727649128487))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 130304007577765) (.fork (leaf 130304812916909) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510351) (leaf 131403384971407))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 34638441930775) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 66524279136297) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399583387) (leaf 105015911211163)))))) (.fork (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064438813))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 106115557187765))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 1564735) (leaf 34638576148527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 106115691307167) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 141300197744829)) (.fork (leaf 106115691389105) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744817) (leaf 141300197728441)) (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 106115288670369)))))) (.fork (.fork (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 1613893))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933703852103)))))) (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 42336231399437))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906933904)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))) (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 48933972369477) (leaf 51133264076869)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 119311307415701))) (.fork (.fork (leaf 121510330671253) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 52233044189259)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909905995)) (.fork (leaf 52232909840411) (leaf 138003542139083))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 122610245099679) (.fork (leaf 9371954918371161194702) (leaf 1843297)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 141302345474265)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 138004750229707) (leaf 131407411765419)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823949)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 131407411994799) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419347121) (.fork (leaf 141303419314385) (leaf 8892402629997261095088)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))) (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956185305) (leaf 9187586568371679461560)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023743073))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 141303956250817)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700960) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3244303)) (.fork (leaf 3375377) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3211543)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3326231))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3457315) (.fork (leaf 3309861) (leaf 3227943)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3309867)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3359031)))))) (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3408201)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178857) (leaf 3457387)) (.fork (leaf 3211631) (.fork (leaf 3260783) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3309935) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3424627)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12482723851))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 85771570872336)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 102264245534736))) (.fork (.fork (leaf 13892714512) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156))))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 102265856147496) (leaf 11274936360)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 23, 39] (by decide)),⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 0 [12, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 23, 27] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.upC 19 0 [27, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 26 0 [27, 30, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),(m.upC 31 1 [30, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81366276542474,151736094461963,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,59379802542104,182526178594841,332092513292314,340888606314523,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,94567933251618,94568470122531,367281180872740,376077273894949,499222576205862,376077810765863,393669996810280,393671070552105,499224186818602,23356280875,55572729901,57720213550,62015180847,53959954480,57720410161,62015377458,62015639603,57718050868,62013018165,195732667797559,195734815412280,230919187501113,230921334984762,459649822396475,477242008440892,512426380529725,442056560644158,477244156055615,459649820430400,512430675628097,477242006474818,512426378563651,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,58794152010,63089119307,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,169343313154130,459650896138323,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,521223545458778,21745864796,25503961182,29798928480,21206896738,56109797476,59867893862,64162861160,55570829418,32174977212080062009451,208931102888044,195736424386669,208930563919982,477245766996079,490440443531376,543217001664625,477245765030002,472846644777075,543218612277364,543216462696565,208932176760950,204533591281783,208931639627896,208931637792889,552014168559738,490440978436219,481642737930364,552013629591677,244119770468478,230925091967103,244119231500416,512434434576513,525629111111810,543221297156227,512434432610436,525628574109829,525628572143750,543220758188167,244120844341384,239722258862217,244120305373322,525630184984715,521231601340556,552018464051341,521231599505550,552019000922255,525629646016656,552017925083281,31947657362,33021399187,31410196628,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,26576785567,22281818272,3664450022650534889795930886305,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274910391472306,266113224183987,266113223659700,274909317206197,274909316681910,257312835670199,547622564827320,547622564303033,547622563254458,538822176313531,538822175264956,538817880297661,279308438048958,266113761120447,266113760596160,266113759547585,279307900653762,279307900129475,279307899080900,261711418069189,547623101763782,547623101239495,279309511921864,274910926442697,279308974526666,279308974002379,279308972953804,270508584964301,270504289997006,552017925607631,552013630640336,30507002302834934255472677865918675,379611858025047785011482837,3723878398533908715133967536343,35421856273850892062940,33946116849130403926239,162184964348604983428263295673479500003,2416744297419774144179768430820,295012731564574974149791974,162181069680248262223061613017412341996,218841106616742743149580527,27451673835331179581682,295005647204103767823323381,218841991844292096164040954,311907879299243541086212348,23909610725211147211005,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756062912797,411265941475614,398071264547103,398071264022816,411265404080417,411265403556130,391704363136410020340699427,31289353326164871090468,33650536567599693697317,33650680682787769553190,394124871286943072905269543,33945864629959086248232,191337842970921,200133935993130,186939257491755,481643276636460,468448598135085,481643813507374,472846644646191,481642737668400,226526510551345,235322603573554,222127925072179,508035851194676,516831944216885,503637265715510,516832481087799,516831405248824,229719520423821942130184506,110874169659,26714110299565811962173,257527913381994995692802367,2079954478262363281442927644993,2079965361398734984301899256130,276870726549865660946780484,111947911493,110876397895,20203726429766389912307142815322445,295012141304800008190693710,114094936399,4209126706414113260082641113424,3783414369405650210799482769745,473913975381508598435877202,2476177510334555939557612818771,494455678061052546466845013,2297839181240535331792960917846,3644784427818549221701916823895,158197117715687752731464747466059223386,2367220645020199975997378335067,295012731600610359648588125,2169130895921137032381904654686,2060145022143449308805405741407,2139382855178826834701491671392,116241895777,1911609144309427916660282003811,102822875492,1911606725867492890238977347942,1911606725867474862646328332647,2337464144601039569515252420968,301056917940763964056211821,20852783344124462227777016631529838,2060145021258005580073207730543,251485055297462513474867569,2079954478262345256049029517682,5709682305685905030576451060872606052309700979,291385511383846930658562421,36750364204313750999415,295010370147117758516138361,2387033736919700929549111398778,278084965896596592349352316,19797493857452180194914308276294014,19797493857452180284986300823703937,2228553225847193157073919119747,33650536567599694778756,2387025268239992790898769662342,3268312835528038054057002471816,126291426936989628764777006963582243211,102823137677,3793203040733890052314861670798,84567363984,102284104082,116242747795,102286266772,113023685013,102284235158,233350577923612072974619031,110874038680,101210362265,112486945178,30550979072081988686237,1709784646780773366659653855012440492937631,113021522336,83086161844304760700203810415336296867,478750269027835068952154532,3723878398533872666537954611621,3819501137640591783,3070237586602510439716137669032,2198811231504886504404969623978,113022505387,27747218134252147839405,3783299521305122794240196153775,2228552016921391556843253535152,2466236504464184582819367489972,470287788290532664729211318,105505984951,2297839181240481227019946037688,67797605706495997883648211980384342460,84567036350,3119739471842978618173023195583,3070244840157428127491185906112,102283776449,680645826161727554313344698854611398824387,83086648552810605844948581005076337093,696981374102704108421036125896660724355527,85080896402656397139494066357909393867,3723877189608053071708579172813,102823268814,461828407236833154376339920,10304702164991478401066422056653267,111948763604,28883300220580992939598538756723157,301056475002715806500065751,84411008364206417289128929221346529753,10304702166201142054406405964435933,111412810206,102286004703,3773395998924588214412358717920,37192671763905632932322,19797543375053751772243895710323174,83493163496,111950074345,3793203041324257920268678074859,3367337155829698741366790689260,3783299521305122734857978089965,25151445801896717317554086385226222,3525797111177821447951515521519,1911609144309572040648746340848,4169529558678970041954773570034,4080405130438466144045274894835,114095002100,37486594478856213500405,102820712951,102820975097,3080149578991026791500423827962,290166991942058345046610428,284125610047548079492993534,295012731672674566863458815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1098892359874813518566709660253747499852294311509363471518896035282080714438465525987300641012470917642030558398468387034329163392201938261695730429505187085055114301861722040681503204189801287313964624827315028732287887912964882084101181526559811493021054305146820081691247046931063277251217628962108705460864177132492843191840438339528983091765056161844918048214076607109022588800056057065437986772744971527171458503068348651018924445455510001915483796270555144818689802884131458493743652338600933495712550419091658387216475638888860835772962701649896404260369093482344804501228681006329765613840151560821094033227084850983304537995547141516185777263816799889497363217529096507192664095682756107971816483957830701450745484834257674908882869760813109885359332394132366112604866057747558746803796779012388437718217191057257217317390750632304684181404925769764780700307632478806385356643903726833804002410256899294655592195774799162804895451017198611457141195628863366046546102747406648149062901902685963433880563575280010527815954222420495455024019638877802263228370320297204323826125292939467431383733940745242331823790902466290484499013365054955163962960049206549195683849121320378490283976467102146801348775654828707068764535561757910539891739160929524120698086803150432657238658675530920590907948510395798973745372092246598792373611493649591174320172996198936676407854475682896254317154484991600386420743399018097730741767971799866157470039512399946302933873172461527077165691672221377463211159607669627288707878771216435024327027133625455509717898982538186862789892656441284500007306123708608298112291107939827251357187707364987215385927032552885642237005067092864655540306615075512256743995234364504131750892939579036907644984171064836451171071294938880263970804768415334401068507104060800921127275504129993489137882004956743555298886201931353440506959885981442682574783311954839158391116834519522808581514852259575681781256704164749920256893124392193538569882546281961601952582958175325404936895000637864965402196880876891437913724771304628488896367862886435365393528984548000197091855932420015509987695122896599304159865001333879486656823780835154768466870917623505512979962204783439100642675897199569941499570397010800830975472263019108007915774245355811825729248750868394419640961291050004009657804659946844869104206691392334195118923466178679216933548483580676238400735923675681548248245954108451781593950241303587242301801910350036259483889704404433839319077290587710428011532464638771962858522818256958476552321926822120485353899914928828989698394807067627640102038575533918863230290937678672848234546980238953984094567794896828380302172358468711020860727154997153982887970228212643579926544207110787275807310542444463106631308757301382180166228628466720114867772653502211620876883602876292896729083620394035225117314391469580608379908710845719609727818172835654753562804933932363733047890215492606072315359682569084860240303293261622731086061510697245635489234837980898114894128566039474645639028517584623447413821057633371541933497354639562226246013639473908128142768897853717762021598433638457637202001587343278403545521730268242944938528641007189242548210851301572459483450495607067123608599339403378779819768754495316888424509273760269352486185696009037634082405262650203181644873465192231652706641959727864640811368807297093464470515837830976489505843904872884148406810657808485121430990791075386564804941233852740492644093736778985835227037073622583866285523483394332956882385108188848087538000971360196056096843321081685045432039079997144771036640521360148211319361237151829177574898633368583456233810988396556070825246573698982216470728191699623791519749820730264016647539400220215712361312527216591173216008460431335493633415152603282466149712290685715200938726960044563289841646165583175664894088479911306466939232248279553562572868121092016285586172683290105209029289200482095426416762819480573618858242485394029047202408871261800643184844386341645804514122638668892065671908859585900422012284833227565180838976064597752042426083180034553986352665197429014835266045479243034456259012285531204668364189635391903393973816473906994768727459047707974620725836421384984208971810455218518471002909380962839098472046865741899721980438809280437703310202023515490159739922718100817922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878399419406515654096589312,2357267556681259363553881133569,1881880445346907620353327534594,1881881656486534708601947722243,1733320387077744279796490441221,34536232493505190302215,297430878405763610013012488,10304078169458791172989369094705673,1822452069906183584195434549770,1733320387077744297390018793995,114094805516,3367343204000643734258936058382,36602664210315653419536,24339961177118580614636569025352209,24339961175909654795021939850646034,101212262931,30506001937269466253650626960069141,85080896432399607344424866670119424535,29856974740725743986936139547644440,3793203039553154298817187156505,696982703330798953933988280747377105998365,30551285336651353068066,37192617700917553009188,30830530399284500837764638853992997,99062551080,301058836456188620449813035,70456386216624323759461067773664432687,30506011840789780536712606355067440,250275686881884169804550709,111946928694,115170382391,461828554846790351815905849,24177890131257704209623073411109436,2416744297419720059198232465981,287752387290192786956325438,30992789678531565930457468298039872,1143524199062165876717816065697966067055014029132993096,30830520495764186554687255288386122,250273620774712451441103442,70452816175774495827795735522111001175,479958604479581744309408345,400169500385016218778800730,70457359891139638563532955323616924253,696982703006230821012279327862065770959454,24339961175909507221069350174233183,30506001937269170763452083643093600,24015403004544226530929624579445346,1709716200788819072073887194270859068346984,3733781919438559667073520112237,25475914766627096899847914417197678,696982703574227489305465605738508566008431,3733752895034952956850417570416,30506011848043778176258150432543345,461828407164757958756635254,25151445798269497118827035401425532,2416735828444972180940004954749,114097164926,4209150892753042071183292895871,31073919300019440015910396881048192,29856974740725743986936139279012482,2297850061572911867856532836995,1862074615562766671431707529860,17282663238321047520376376388194954,115168154251,16795697236111732773941356025647762,2047375332365407694500056957029573159162515,253228318989209752806616308309103350425,2416716485631858346873209000602,233350430241601706659713691,195868859424670205243167407,227305210955793596409877200,276871759909884336914338611,1306821874378639892923034862448547619836726,1127143484105361283242513704719834246779706,6302382017584098133895671348526097646775727582665596703547,5554171959130725894551635455527741647379172509527224858171247575339908,3723878398533908723922275439494,51629113488048931912846116432671341122364113846523762797417394,30830530399284500837703066202313651,2069084293485586416375462112269365154845623,25151356598887265412911171535934393,1709716202168250777424907123517152506123196,3119681441632695635102310732743,127827493559350111522587738363246799086946172602502023137455751573030559310494220151591924,1904776276067270436386909508847983143318991148148826275612778855483772795618235391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1160330033781661769180992112136020081083298840019720093271672279713281176131698836517424640728205229329848431643978837469922461093692760876434788906000080404894864477070490676795838897144062466015497055378474593939729876693437080500030039075706518181207998046368644967576084742584239982067998595108701670544773439126825374943938057029029385008304741367968807566071352378546462698208593331703026976695304318935010139491974084641491482367727891728713316564418551051974950790208784609304434335653051752027086197442277710266509958160530105038854075664747785810405085512275551605941178808837145483849170962505680982913518973733179768606367062487943123371888013194828308931859849099194407539029845040926197674219786293284548673757401400966985645405602567732338307490197298455895246472757392764930300975790007087351658081972553248928152235733458784125233624975984773676222976656019220924984446503814052007851714738596553691150125132921742443454876016962186925314781410328362277344324720843340387908979805739133927639638652408327615049242245423201807883386273743752925386647873597242763841150705895546216050593607371363132218978450354399386334201560847540355034027306526642040013210692538750186767428111310432693695097874813832637384222373477448365900554711071949526382190155785221264336037965087741365993618018963264225438161206808560629643709519582709497808870432659695991630823225849304059630356538653682588868703977289850387058765517802797248910280332570375803485169215077545171140035736573562616071249464101919329436739003790728366965059872976224169370046905863293427803487900440489579193351423709369315098022319303371020842547437946064466517174674537322264523373678991567715380007315342114033916055859122996570077574079991856027740721808134881402474425387497082493570345315710713206577369387061205023575135703359134277800229204614345030134847356737850584442450775630486702787467597086795042100897445726023311463166337631593950420217340362443663962222376993103896919577825897361387067877734370883736849631314043290201697969225294127481196828869850762122205382705008625809079907361530384570068124658322428605441831045961445756958503748969573789288846840455356131534276501709234102473873031899035478583396684393532532654504512725864840141692917656196465465363823091645809551959987285954824831785536745133159449485214263252344538195801705126639189624404695706651535910947348811372252809455908136004109434502870785279222285640749830734048317567344167734707853571007704846134857027711335683973335322077338529069642334654564795412283720558503784891553163544417207541739012215216326297647969724217823192029548789882549802820825403983175500847985409635077928787007424625996080726908146039450093156767654039280891091070138614692629601764008033705432698922249780683798235899959921333112173346214879148752201207327529498997045470565690891967817245037597362276800120866861853343104015719963663146728428618087745712637745755059024965509228320575745380854935332516017625130546066983375654876541735186222786029633697167322093489013491899238128744743872088789679595816082184438979447734446882749216489909356593590)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [116242879560,25475914766626949163759140548285590,24340010752750214684828251816760659,250275687062285475521107385,30830530399284500837764638585558481,769333742380871354234905785789686995648426556593509842,2416692306967892101700038825427,5122812812456315657836963214135427556600978198766575698455997625308638,250274358464316019690313185,18377186199683416069199601820518179087879935487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2551184152589690611993288323453934504653266642511601058514528907889325571215759063315346898790283196380649827201565349246798483901599931803396600966041481479093587523398848333014758067477467548882158287142351925952598446726834255664277185848547173009393249677090247958043312464612411824619653099128410985523613507346827313506628380234936891110216682451168591286237758450382687487006699623368607401064519799245659873849530572396604020766465117007029941498751087555929784525885935092329265263096770983981625809984859058165320938303244884948253036152055630707342087466248691225760986881266956659654110924713679872329092768878863867258373953229436397933418150536151201025054505509256953388016883996630451880340052028179906253161429058385209607281339121412342687527111724261649717393612943671108183201839299540375294687175423722349566187754120712009216710785116401183767899334896712432635083527934212359285444908695714750846982473415685485205440269664379607184319723075745605470661109351861840579113248145222124925196839784721008409915407844697654671909621961237947495870451396007097792418157636956978721688558278355067536189241262041490007984737358001060749137673755847368554988878480791818960087970928791903375684080961525213527628251956671618193717535432982380910912373760545690556475748843775527976207384117678691748805467806830560723319904530721599295070592533562119502272839619994541583475068149557809300019605237038620570668597318708957522406481554546706275666454263459237347766360928005213677173706190501827189500510802145001390443559102339811721264842650560776756552560788684902749994594200597606031672094121688203204081810039304216385629034496340849049002458505122850289150238994721147721040235607433798847714753800796034648048198250246935857583901402686067203863308957538853894858451463762791909077714677491272499689935877659862934938282234629180662016767684374602527991617195767025845059380817972616537918797629352601768229629297081314199262970699135961253233751378443729379742815863920068581745843042494306750010467571327104799596128538655902563202938201517009650662516488317313305015062025039559213151314449550989617821594783934845184216166272957077286132508346455809400038301191665899323046148046757257492510679842162354610337753958778372111891571738262249739832541680964518729058378825465020665702741891027028947653429213699168782656436878753851069673682767590100903705438336932519030093614598075643180086401671624956801206162730677668239559800804398578275890849233308289624488970003964180628043525616004769000880382190770375895213117744427077257845265571929641584335981379724212615980580764105960334431553883271963184485164267512006658842220772978365300476024137714891779640053745897136323606142130120618718046862679970052668672532116940484089891742150939117224880)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3763492480676610742045980366388,84566513212,3783299521305122776637540636223,102283253331,3773352469772257303688145933908,3119763659953011050723554498164,460609887939227939716798069,25475914764209097614608468057953913,24015403004544226548948421135439482,85080734083956028483959120700346537599,3367345621852282965716307154560,36749283285420354082438,3763492480381408725488492254857,31289353326164871648906,3763492480381300654490599134859,111947454092,113021064845,3763492480381408776077034002062,374776154674522877107836560,3070166259093691429063660082833,67798417171261757632956485501488141973,3654553756924295329479977211545,2476177510334501825987165656730,3723878398533818651929728489117,114094020254,4209092854719988327434923939487,295011402660312362194179744,302259497341767517918795425,109799773858,461828554846790343225611939,2416716485041508486718147040932,4169663750920776907672069609127,24015571418791378817272311907096240,3723878399419406482655862363825,3793181271361012626553895589554,295005647150034184015812275,307104349844871064906372790,2387025268239722568324058224312,3819512132756870841,34831632655246777521851,111949289149,3070233959382329738058779629246,3624823851101936661010415195839,84416120135595684984141948115236296388,489630011036498777707058886,5149859945552664878946520334322370382028654624297144653827790552110797,3466348180898822679940456748751,3723878399124258614864468776658,3783299521305122770042350180051,361484464525216039005656790,70456386216624325530816945786311743191,32470161148251430590169,454574999821002989960435419,37192743583977506772704,37192743713720954689251,275668146031837441188992741,696981374102783361978372380764608531011303,1372183347170072644343959051302592266409719,2228553227175809090343743526648,11240925980017234666701147313278076448075454202,696978714916565614411619260651752140183301,3733767409819642805337719969546,36749391385007697303309,29856974733472189105270564448540430,127895220419994674564521869248765150071068923041551,33649779844097590302481,85080409535713575534448343484636206866,35420667275173707650836,36601258895891119216406,696982702356688631741398027796764844824343,33059484033738884519705,20122527447360128641001240997893917,3773371812585659403318149388067,2476113429001218344082526770980,3793203041324257920268679124773,4540129834176255783,23909772878986988361512,32321614270791040505642,3763491271455481050852513191724,3763492480381300700669818607405,23042055367062242498177918073968430,696982703574187872805471228394173193688879,304684727102000548824913713,156867403239209395441178988403123951410,37191554706249824999220,34240472037204135483190,3763492480676610709047746139959,3070293210325411401241468671801,37486702611429177890619,27451565702741574981437,470287197922664710911760191,3763492480381246595901639006016,459410703171527897864083266,295012731564574974148908868,680637185043761743939122031412482794526533,3723878398533872701722326701894,3773396000105323967916474636103,85080734133505069652937873131429992266,270826835159379685299525452,1911609144309572045044376442701,304684728561435138729613134,6302382017585971597959448450438283433320543926405830514511,6302382017585570233557837175706607590114098915869795784529,51629113488060990684147313302281522973019706739275934241363794,51629113488060990015097734757009153649871088591230547605034835,6302382017585570233557834173801046316250925424728572925780,51629113488060991353305802143388529378216911982144031070852949,6302382017585971690504953814969373710438754787834401101654,6302382017585124082518319917034486644482601426123558197079,51629113488060990684147315961305530951689328932846166030915416,51629113488061356461078959263572961244590204918728940437870425,51629113488064279464353621069409368614255637484768252302956378,6302382017584856522588563141965337839815337076662617216859,51629113488055144008548411145336338910540223459151923874862940,6302382017585124098860513511212134843898457328740254586717,51629113488061356460997277537725544331154231905899754777450336,51629113488064279330483814999162811687598423472347653630302050,3763492480381408751883483223908,3644650234838908650420291540838,276870726712037031118575464,30108185147923100735337,32174472685761461819242,34535655966782998517611,33945288098829181196140,33945288098829449795437,26861594246142497986414,34535439789602838222703,34535655966783267247984,27451890065298370402161,34535655962384952006514,29517817253581004347251,25385530408289024743284,30107896891158669956981,30108185147923906336630,31436639013189729228663,285340291935891636538873721,360275537912893099765471098,340930363327552033328273275,360275538129070279925766012,442483380261475680100226941,336094069753274360757032830,355439244338615427194230655,423138205676134613663029120,422945697694222582487240589014243890665869726440092388666323474306,233350725623694065024931715,253902021312832249476519812,406213243949297436000262021,411052636774753270960887686,301051014243997462827767687,1257898213499540007081870235528,3070244848864345375677988149129,1257898213499503969488221247370,1257819624170995367112986007435,3763491271455481050856539723660,3723878398533908730530352502669,3109856503562975099229216085902,30911660032861337989466484223645583,454574852247050402700892049,10385831787687244639828752843970456,493256788495342665231177625,4119990192014934616617689290650,493257378863210619048630171,4090253029095270880087980480413,4090301396164705704361229621151,4209078345839049337029869606817,4209114615680069486109910996899,4209143638755366494641562392485,4248692427096181505826641581991,4129915477421837873158001596329,113023031210,105504937899,475112864947218479671547821,475123491568991181428037551,106578024368,106578548657,106579531698,107654649779,484794898125908214825686965,489619974782594029768021943,109799380920,109799249849,109799905210,6302382017585302510260638100951250423630565107172479047611,6302382017585302510260638100951250423630565102772821923772,6302382017585302510260638100951250423630565102769063827389,6302382017585302510260638100951250424220914962925736400830,6302382017585302510260638100951250423630565102748124420031,6302382017585302510260638100951250423630565102771211311040,6302382017585302510260638100951250423630565102771748181953,6302382017585302510260638100951250425401506583643147704258,6302382017585302510260638100951250423630565102769600698307,51629113488058798164055147322992643488515919392048553469089732,51629113488058798164055147323317171954157141139176313711204294,51629113488060991130211220592186592512304543943327450954176455,51629113488063914133485882398022999881969976509366764966746056,6302382017585302510260638100951250423630565102766647908297,51629113488058798164055147322992643486098067752819295119611850,6302382017585302510260638100951250423630565102748124977099,30255578934535570724812,34682797512225863112653,4863988760683452368,769333742380795123673880319793777092102469214917072851,36602663928806581245909,423138205676125801732085718,1267804147680352996499180034008,1257898213499720155471990953946,3723869934872273547237672064988,2416677798529620899475105159134,287752387290192793398777824,34683229879785960839137,19797969280834683930549271726266338,51629113488043816166493614733560513549652949180899898229725158,24795342688717003560939,170825595388028443832807280296320997360,304676020653203709486831604,3723878398533530386369204688885,3070237586602510439716138194934,30256011341682651273207,51629113488050758789892780060264410429015122680550844098385913,2060145022143449308805405612026,2476148492572930182314990344187,3819512132756707325,4576066273292425215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11287171420601638744374237743118540301961240756066914510004940012997219112123175038575359509419773248792953263264457330132530157099615984661013816987076065646276346116457071020691891723319590960957831837448528931843803329505851989047140738352642673490708379605910542823781417551741259929968317342135819343749876112916208336201167590333368914379842205395311469357555651982893624362313366790071447709779090293501360025604250571626554629691213614822089806851217090326159223861576839791476501311787070503055005400850929945379336721316417496011867964543017265123243954482694894915185404542766883957631319784024572417375045708174917971561624562269564541566475104219978552181008511538084888240701585953179537083123378863226524573061997162720078719227814738126300401037648456041525701835267288471403846826006282352341184369880306584015388214103883955422884795392716327143343400757067660490772328243638092846553300380631080749681791172059804265686267155850466605806623623508077967619288694994799981769427623937389512862096006170521522989047654986642955666027308516807491562184466461069111825427011476654520738095581762659442908216941163945538346374037995267164892085192973547357928925401203158389919559319494160149083777920733540543563425190265547728235673186711894555757667479281612941799729285342356443060537556620591398360112697775456973043223289859850390991771429769343230026875544991249564921796171537773003109825843405204532955985130058252265942763915122487261159445605053103319963837602219409286062634688069871274622458824273758628196005135441164492339057707343002997684665263292427626867517922444178835274829026919195031474359110406598444504494319747448268431498078244838549999471011096352351070295933173137151562719908295866109202743334009103811351584066274803871913453823698465803191728779217208571041309980803058391953892164714286927870323029174364809473121652432057883000715544773661813915097750568654839158447756825602501510053395205370925182309589281759712779310686821153436872301835159665277858158057144423940312073126231256903300044333539477110222200389899798222710480317847506697599832648081647283107119781916676045566394862007309685439587968980265340592833164479986924473833425896225897004273685381565714581455816573252516172578052683793861624325794966883897553124194714523512244603177648651332832137173572546851219111610649444477549372723859493546565854147184569248805996736666428256181649061008157626412068400467348780423835293795260762405345648522951329847891445959054743150236684693188886035145403216010579158806622376564372318358629543951507553837024474406399481870917801108083304949805390881725961130105189766962680561360055364419393210206417470973230020314720907314541269589010518286704312625452710279985825531845705221722371078193772898046487124392067818007012843403006693620038299547553712744833316242676139606567827325424845646723539091009146832540022578768389675250783354561652263942863671538744194938053064709049533443468241012505469879482782618709924891855533307423757086488595185667836118057409064874726452202542387266088095088528341064841272439115775215208306417424212359205038889533226551485494502453285248477210157894174881657751029118764183376491753633199521001908202722639403214243076704025045591942388152201226246530192464705134313484611404056926472790356675840377727402119622176383563338099290841560038640515751123211197005109795284539744606483963897655594153987239362171072811910912615433864945122054846208004944638976488390704392642008193240512890482732297008314857232266652279003940854107755030391333215000802769032065896731347219566113930240944516868358432177513209085925200568382077631456287706517584030015268705119057079731823185426581429644963717311237521302445253001235902466142787461)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3733781919733761615448401385472,1312287004127529658985087727291440072628226,34240472021809630517252,162184964378319165392880931968048699400,6302382017585302434030076669906387082893591928890826921993,20447046011897116604632826269276172,30831778316589461103425851427264527,3070293205897184004040505759760,504140958497269177328211989,37192960029468036306967,3070293205454462146271476520984,167502525477800362327216208234809530395,422945697694177676022065884963425573417557342275316011035849889821,302259940045597691345868840,20852614927453702359517551235602477,34683139858365310703665,302267467019820483630143539,3464771155511046821916869794969020427673551252318299078816436692719898,3397354831386724056369099489302209548615416746692806632192673288100130,3070244848421623515705372252452,85080896313483610685307660605618067755,2416739461273719753907621894446,696978715322273227600782983254887592302926,27156778182317086841168,20852832871399654295611243299314002,268409573888093161519683924,232516856266300526830435034282106618249502770473918699181116091768229561342293,3109852876785534289533557610839,3464771155511046848868421979610051327791703442370372285223957521930634,11463955210074349357075638385281354374250109329,20852832871399654295545258106132887,11463966107086756984969322943039960651551185304,70273907758992551989288112285886497058679084135115535284935385463608522973951730505960163170106186150,380172022235761294355241484496303801250602741598984616,287752387290192760381086121,38633489355135188703333021948128843371963789796005412434880597664196578198302422889881458830173452474884170357247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1170672372292530436957590941499305595608719081889396859741739374261872895565510071408035971749278184551222313364838912404678803205905399003999364726467437449622818772758856658416653148869804082327651383448771272107131231959622071146413644952656623631747404344683972172553406476505613210772901245159719980291068701682251336548940327334787765441549256323745084716788964443486746159924521359995499778182371283621216330016010326285411405610549135293124235764972554954962648365623944941344517690697440628537512766813303848371591531525138405601273488454103076712056723943747481774617047186369879299232161710844457993911833657204829984919776004485100191426337799974013399937210036078562355156674613170438506518671064327232733877679274315891627675616675089077389520436242377885479412260004662637893358675488165600917128369621787336562250944113338169601702898352791157464781305783029081381276582173145103096978863235020826662630424717037763498067148862608762802875626240105972106198156993950088205763232586424591231590896893335658015272849638739025352655941887565461847174792440492641240493691379892928659565172920654274374177252642757380306047634156830221249072210375257197053441546062183503891649159772653834661811114813379730080039490108415412000588134365961290359530118401995805292754487555248650704318955988696149901893776271367033298503819887043444842063680122348951567240206539662307171452503505742424911916744080501058720469115816301981291451166806920893529661511517525011386923055029657339294822434510224125472501229960189647600298951902926699267093850553133719128721363754238882622212900092418879984270309688053282801742943135309335660844089386890245792012096743934272956573558066373720074524601414701041675728381412576206332247994825180086770433897900085185053372029101361335453377468303845311870118281107056628534566061481603657363538850749102064862689970959480530103574071430560028054958830502979546879752241372894286520769123785899752579421527756528018175877081233092741438162351051398554804282492122848021029090531977599029566795574543426947039851632762218760274584293197403640983589179359476704995934091510448674778246267985508202808421763281396862020896856301444107013580740470570031407123739144155201402617978616196587032840335651550200486613177412954413007042611922483591977911780499914137717050677412859949397842519188330740442471096430938426384707151558179199795754715009304406912700126401362510726689132393086961438421250589762458685754030171346890028576285390773483274134466922876109307304952990106270258680705647787040682502506789722079519460332566434766487859403529881932714772579225284688743915109143799514767500353718210190895024182969055186952335809710116947948515946711969694969637333918563570026360105952800278569516817199721982685921912951067592770968694021541112299987521096288369217773628497266412962947569162247287143138105423952623993754376641040540290383395136478037915891836853645754330339406597560072737418402002)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723878398533656513554834758244,769333011273420458626364914384443848439568778857192043,2545499727155761662119159405166,2545499734240176183113789086320,3464771155511046848868421979610051326655789459690443279708893268417287,94230649609,63810651965122397204138449283530169101,1049896470536797712518548265745,2129510768264001333967905725209,222468326869541567297985307,51629113488043816166493613404332517764737076277092837949315870,2476109802223759500195002424095,6302382017583473653136427985527563402842858643189029804833,2357267556681259348156956908322,28383405305946495565142997360386297019910829651105121351960780788194843466,170825351969399007569511289821665073997,769333742381094603394602281502884546518152376393833301,3464771155511046848868421979610051327061487172992268860706381335108603,26714110365535969745917,2337456890013122228009368132607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1592836712864377307581614072854305467792715089170172126817764745796384337714085157113775012054005420036695315266924672722417558345224877147086687187296313162210336488395333292826569128458506809482059585892438808371467679909453614749704936791011810821803405168964604173304041099303356196322075968738211743803937833078430771134555627167588397117779388511011611637458183041806963908491773358606747508821377434316696031087205641116548308339541599574975826315680058186042464163488729735132859774385285942008281540319738867914584716187455595368117868789039528512660757159572841763678891208833617933281196564833278210783604177142124931002340725354786816017061163763285136741927031325891923407191944715355229249341455348325466885234882837236258330154300027985735056795080451370065674270561003748685306154834457128223497204021314816245151412954444462018136536274038812344054999711630221447477497777381430079671070628487054845411481598898183062075098811427308844222423539033498383735669220597553625979283184019515853928787630390361109550303674145524376810287873736533245887998648139106232677496197918753336672319144521118793913926993206232997710070913680009487097570035418296459845530730624154555666331061276463982879978630859750537062461561227481824266078157702453245719333042708367333994353518281328815324921590924035371599459767558537107553597055600915659715115466162639300844310279326190187141098438036530282015077844658927813662932625742572883269469379320456463393640935140404138422932911987262153880366722720929076936424386275058173059109482380471096754341665014781912303058636730145091499511900960497291354520838022526506510566724974097572343701650544085912715382379631760800232308892698771324781592753540433859517359064871400645446730084003468547561262010562675473939793257902200019094595021671023569886642989957393052083426366702713237767000479051794445120746011693734334681720264561384731512231891636137658490901973766968974435031220120689508879819691474644468508102753534298948774796138823673810441834199669155885798988523911050143994624966727733227057364710003031118858541530181409608189728758124330448835193968898736346735297056527368283728324193886297262689292965644898543950521944135703923560142771979765837246248737585385789613550948022936152492168078269381020505491383642251277445646129229462436562986045381554684663062276162582602442371455493562739132376707827588061053806797859924755690657297437391159551181389366661283548787368403617802983507102154836242993875349052448440429038590540855348676623710725194218233239603482713036018647352700945102962592243997189705030425190287584788571835789741337992604909657301213101400425370021960690166228641987751049738335013445099336438681509426478902783904684064059102530066538815530767080537404088215789425615346060770930926920743991115916381162031264834846559458313344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2069142770024421090915986617416159221914625,3733781919438559667073521163266,162184964348604980624268238839980661764,264782796933714012697238534,3763492480381408725488223820807,2238410805652363463629657447443,295012731564508993519983637,268409573888093128766495769,7601842432611695933899420826577002598989982170316887235614,85080896313483610685307660606423375059,411048357058066173695499477,232516856266315340188174006475428021953333538163990670326464350871203610336473,208709403989753979929430320979849419994,166173297343346817027320409715485777115,2099788120866915185882015341788,232516856266277487556553207283401699211616023057984691401809977339148869803262,218840368692951995351571770,3486308759976618446889656786235,257527913490109977001729341,6302382017585480976104611277608788608902991114225616952733,101211872673,34388838702500582399402,3367337156862788462685952023984,1137536431269122218452498237037195407227462534208560562,25151386309447765522154606459919795,85080896402689045958799755536240188853,304684285551311819914485175,3763492480676610673863373528504,28883300214535773545715035251449273,28883389355890008650011861386042810,443691420259010822885678523,10170294133399294109311005329425288599973436861,680643163324250194075370870743721303121343,236611995357477056886497665548647243200,18599485805188633230993537557567065682821586370,83086161804701564202666733377900813768,28484961778804815502794,2387020430027524740010880540107,24339961177118137820708011818655181,84416120135610193865603353880189967822,307092543226093552830651857,3763492480381300674281539542484,3109856503120181183861853429205,29856974723800044570495395517996502,244588337076039802588686110220977741271,680636517184281176642360187802761217318361,392916535835196397548019162,549962108708018707482251286044621739859419,32026574447605503368668,122302606976214152304122268360259018205,156866754083251370564109610313664568798,84415876746691321939933853713387920864,307100218566825491315858915,3109858921414632362678089489892,3733781917667456045622029196773,51629113488058433279316654143644151829203053158673550864522727,4107742508908420584,51629113488057336974699032585013140167332664526774781068680681,85080896432399607344587011642351164907,37045314008291889782253,29856974723800044570495395249561070,307100217558019175858740720,2337507670653596706381431479794,4080405130438466075862668058099,3119763659953010982540947660276,696981373615698460698393135481845244042741,3464771155510948745202718488445847345984067911410755414054546217606646,275662538654002191240338936,422945697694129774938921176388744937113716302684854181303151369722,3464771155510311149228370336974777679843859886342730308235049976962555,51629113488043816389506515889035465227631396338437520197656062,298639509077468660983012863]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 53843664741715246698873154369384989137639562267588919079074055222149586710666516327100944073226052973627445618945943520704831106740771417917279073083921574176988719274910557094476317830552767929364107509396866941644372825941009358130357280387634488955794395840355504394282709006750773263757111146088721356783476756397851700022523681784307277772441234608140474256905648521973546622717482194541437652188081237342932107967381111296111427994085264267688460365345110447271796965754247314359661114786294333016876040082645483339274793832731747133288455319302806433803239511246271575073627682949269168542566138465501360326015744155802104318167064529053644806933851517099197449268641791782774037853279536748919284548568842344474134314929685607438660472025294313301097260599743963459819942321669758487003083377807009638077225854141639851255751096182712845873356406494541056725981655422740236971450009193808812143222398691341111582505070677858269783791498515822105833521530557407946074605072190353486241169660293631590551178571774506667525471164180466453602819529856321594798628629690898557228463760803295138532311693449784233701386916377801665787667532490318122815725259617680678855385911533643025380867751031184216412404622771767253064184660600904259661005936695962267570228144579640546469348833869140009915400338049530757972258732218523319426456954010501754317336043346457303218105813198228477939325369979477912988076972109274557072968917468824277878695116738818645591664941228411041177157259797663902244373233210147877679595458002436727337059208633485981526773666323610866117229972709828619760823317258518686797981382866540016907654491223830820093175767212215803652356923019665466142017227446292332052346073965593508819027037245690555161362800801281743192451414971170528566230980972559772514146751646505285627407194631121198477734079028757349538273001303149412649397357705066457057490099369530241836748997111467062921964287083350382498906380960860986843193692539138246590954974086315931011739848092482178252822251601301778473185860391645127315775160581041527154348562973449099053155355060934852113444600946467582953816735740048802989024990395215644889603080546073510554456860852841630224270729216587605864970592463446534138238042392647419733052041112648364281799548883132344310229498206095542635097078323419031823644178905210296029956449373597028208548935108070879808526888932558167065444584811246733555759041439397224313014057243982671895007908309742994869380453521851947713739548848170282850630326698581915862870673520907994258314744389744046939050137908441614766570494750738245311726172154968619505710041476524868393189277423353801039297603668656300564084799545141344081089127068087267609268392181118173791389083826869913255237921680987408541291083106975130512043754887945029677805623644849312009288540495290738504099722043338585398756461630981888181449362253268578900080591242083226207563942401529240653611504314689548651118934170581154843930981900472433052182005768721314539237597233182309663254830256773839758906707574847813771321243527884049782)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36455018197933184130560,34831632655242214120962,35126023839124121132549,32764840562511371804167,4129921513785785709194967850505,29518339723916216671754,34978377820153981246987,158197361104602996403881832455363665424,3109856503562993133419739553297,193451598171349688572157458,3783299521305176813237878627859,28042438110221288939029,3549179592655150615,27156489916752268074521,696978715159984189434856885181354175929884,227305653569584767202827806,2476166622032429292946103639584,422945697694198633590660493396164424187913228618302665299947396642,28383405305946897594024917943799019401559556298059842467886308273566752294,422945697694117804875626648812633627991078374829349626891462221351,14929656121781454110424799922888234,3733781917667420008022474759724,3763492480381156550297638575661,67797605706495997293460516603259199023,37192905966481298562609,51629113488055144008526631080011405171504758128565700288814642,285334978570979689565920820,30587141469531504705757496295857717,2297859734160186512993977933366,28383405305945089126555341666877302844619462427479860724325661421487234615,362693684952231313743912505,461828554846816746537983547,290175256083412164899937853,29856974740725743986936139279146558,2357324384901914691888170343999,304684728399169200084917826,19311171596153290128352630305922629,2387020432536444081214956379718,2129514395926921905593511452231,2287990063768852693607158783561,291386101481408735602810443,34481304692310739782954165007097421,29856964820279730287453196325002831,24339961175909212001093382643949136,301058541308287839143501394,2278043023158189261682402893395,28883300220580402643788181124980308,10304702164990592849198520632843866,454574999820996384031809116,3892234614885201898028365323870,10142373488557809100456557798530656,51629113488043816166493606757949120210725138171158774579863137,304682366206947704148237923,3763488853161210035830299434597,422945697694222582487240589014243890665863681368218403560775982699,20040902584573217726409714872491632,10304672454430092956116870290120305,10323273131373531958878941419881065943535282471914682130040,6302382017585124142419314933083827998956214694127146344057,15416493386690639870343116580036221,17525824341162468728607610947968640,261155133526676654541414018,222466703393909317098970756,51629113488064279464288272897174156747065906453095791516688005,304676020545159103629893255,74445774203715787254945616538280205960,6302382017585480976104611277608794653532089187371490483849,23909772878988867477130,2387033729982806295956517428876,34241282748907394604686,30831778246471320627713809648098962,374785156793719442013101716,274454203490631046900326038,42187652673967430688329894578991903749140362885057409045187778789370961559,24339485792427016597706669793255065,3525804365175551058874964516508,10142413177601617588666006243122848,80808418977,2822654423304230979103673425570,30506011840789780536712614946053795,36602664199304428953254,295009779797257610433044136,275659882106665202764095146,577178715886279451109385750502753301634732,19797493857452180447155474391047856,276872497851704879334334236,696981374102832885625458337764288428252957,224885588248971685199585061,276871169560019785146933030,51629113488043816166493612739475101245265450913186952842551263,85080896402679367025142574303210151904,222469064865425113638739937,222469064865425104508821474,3763492480381390772662366019557,454574557099165003281637351,696981374102783336583550101968689448755182,51629113488043816389506515889765631973362856473701818388160498,51629113488064277680038090912987961259449503707757339515527156,31569255918642724133162362432055171774635300927551620287713790616364850521263892183132064257751765334233203090247023975407615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 195607924656085205413131706913986391596624298474105171602044745204047476578712852959598177888532746092063718121006844509080074610112380436469588531104349496932326964615715979563883174381915071742382839092173014053794133053464845214030113401850603678397572821852593100077599548910633234046167559453888551888443728355078006488606026526508757277166273025450864817419641881183092679890818766319645020512472670584844428480292859665976196796335655295426142548892672701958849344571124624669233210924655008242356633806488362043882248303861894180532295367803073573191230999143155135795450202482631291330414833404231154950667949096043273785196597935347834342489564527243596027820991362289673671482704364185948579551724706026305904261170235898255894063601669385474526582846465612440257598422176498497447798809427686697029802453282802182781463572141113514939273408292115619798466791917381030902983355283188139959800109761104176292314248399996495414682937054063900377709908242240354354540599826827726664258231834325626640642886007030985275874634357005331099746746401920988146904372386254975535493695475631342809896099444332656140817818855982718568000389757312953334896502313415818043737333057012296029781831560083799061465866308362657467533051907888568952713101195150656624480296114644749375142447061159071112929371406550407745377505968377753944178369150898200535999878011569809349421716525140899068787556401976178629458084345609899812960428069376184100003900359702372477426884463389511748125175385147770636466954256138822459875607362612323368705625431217085155486760382446378261986506872395771987847607784926356019264237714112114595647704828506207284854511092323380378627512218636052191282849876100586896415222996934596522344194208355528107804585203587918779042744021751195690326265995792172426884942823749259269008577128436497653710337708558543075511350078186789709512380477823539488451335307104720633868830053449549339585787442413727415500907114595430761155927539121462234294747830397961257925161517465156344279694282247135083749966746097398905769499578626580560655506524466651361830539283751305823827559364983222914607330453474992878957852270631667674591537948076341525844216115614349735869668091212590911931838149140939656036638454888741529383228196003571931953178752331053409581172099994367687431161375620323639165983868921270671313071152517979513515709534578511522815214072607317484083473109746968819768519234750827481473327098865024081851609358923638817506781053151760865363674406627812461790327880555955753137717051773042697763019469363920864424979139520694967655777435136471813579173227791842264930074761544539103378719925229881558461150472596313003269600059845038196835210177158650982281702709665234636346023258097499206952419587428178935791253458094393381821915009514735677210760907156543905830486328995542616529129233888372313887313805597382523524769140149839223264742857846585741458473109183650762478841369955410057726228140285803804251455540889864693337364891330540810081804081405912109706056522981745295528351119013482698997112354041665402890618297733374223165237208907602434616082747237645862200548816594107822006931900021573509130582597537404162541701841568)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [229723357652873638582657125,769333742380795123673880290083216149289391203418873958,6302382017584856522585902982142421365699599769785218080871,51629113488043816166493606757949120213144023044233361494876265,6302382017583473653136426606194960963223283463740313182314,295005647150023188899537004,3464771155511071392747801030720759678175341050688176331510618842177646,116986019511631773278714811225905176689,3070244839271966386558696988786,297429992944022646649233528,272040631477986096472170620,362686601186334227162308734,51629113488064279464271939343561951700819664471939066642538624,422945697694222578468110977456592615680130432511390565435818352772,302267762492004611255804037,3783451845220452324605416939657,285334093019179959473774730,26714002272539253153932,374785747035484401603125393,295005647204103770776641683,270826097397764715659141271,36749301299813494136985,10304702164990297935546492332056733,257528356446190115056558240,67797524626382444011397843746247811238,3367337155682124784364033810600,3464771155510458310712141782118224114790260950759392186373016641052841,10142403270453787094221273487941811,34978125583382422364423,34387757689040325976351,307088411101201899805122849,307102578200817654910198050,769333742380893132306388725851348651623346171566334246,2416692306082340262380816703783,33059375901157869920553,270830671523630291931275562,270830672082147016887116075,33060384775652712030508,1260165177169609706096111527340017896493736958324056367,304677201389016578637832496,2297850062753611581562071130418,2268149173217337386396398395699,243021246520722781740605752,3109856503120181183866148921658,253908023169185270478725872963636601148,10304702158946406833337084407161149,1911609144309572031850236911934,24339961188000683932649102191534400,33797912333214169735490,253907698650631610280138872415893889349,251485055405562098671296839,11463966107086756984969322943039960651551187272,33797822254624552362314,276871759909884328860098891,2931567749578026543114636861773,299847400960540079474614607,362693684952237913229599057,15416473566350498960768513977295188,37191897052389272592726,1911606725867474862646596968792,3882326258719940343936451813722,227305210955813386277003611,19148456740462739556785849406529886,37192960029470452228448,78432889818080562102233055728447398242,3464771155510703509991006950074171869188261548270120225985591881998691,680645826161727554313344410589044968661349,307104349916928658944434534,3549205980934087015,6302382017585257974113095470497754290335819178842202546537,51652612997558112592234,769333742380795123673880200951533320705973803879735661,31436639006588096061808,37045295993893917237619,51629113488043816166493606757949120210725138297263982863163764,442483380261466868974723445,459410703171512495842435446,302264220284781502705279351,379621155166037737070305656,295004614078322860752019833,272040041236183747312165242,769333742381040158215894931348729816104991355880317307,233347625940143951204360572,291384329711228145885454719,499298908349725261288808832,251485055405562098671165825,2951402603913293970901254087042,2456363213789078203247221776771,3525804362961725590651708678532,4209143639198070324804252410245,3525793483957514632296224039302,1881896165367509749794790809991,422945697694207596978373397596563491634226943758210878167297270152,1109328479248702872074074792329,3783298311641415384663353434506,3464771155511071362810766599347822358959104712559504276468066707808651,3723878398533908750318340186508,3763488853161210071018967540109,8600633083084024112648552952439182,20852614966144051530118307363594639,19797969280835568923860868998013328,10304702164991035805239073043882385,28383405305946696506066080615623472205225169118608726059912616417450238354,29856964834787577992600490628915603,10142234890053606314054211425575316,7789386226204146541703005213368725,10304702164991478743359784409112982,10304672454430092956103678298136983,422945697694207596978373386706861756803979774099042743485297729945,10304702164991035931339861804753306,85080896363065285472934564519535354267,85080409535713575534448336886492701084,85080896432395979681468193672747458973,85080409565416877166995646704291881374,85080409565427757499354152972433269151,70456386216586847059251190246918005152,83085512351595613066579389929799950753,83081780358507099588829801397086462370,1372183347170072591150042396548027456463267,2270445044578611346956605496415831362970020,15612209523925131172426983630989572082039038373,138859427645156520807110493202168964544589030629798,37045548195469024043432,488421675008220972444623273,696982703574217560389443564147258583032236,211586961295173613380837805,19797493857452180447151076344537521,226095842306254599969644978,28383405305945692267868133362251998885703685983589890470220164136313790902,3464771155510458310704468764674208874002342426537946439553223606641080,2436534410725430145565474988473,2436538037502888989452999107002,2228535090779325331316591239612,5709671416649351986860485743364149257653592510,51629113488043816389506515890090269372891979665856223241806272,1146449026225405697565400387889060248429251728704872908,17083421740314368055436590083911391997027131873,1143454774121497694153476592961520997231281315300221420,32174472685761461985773,2228539926335264039821157900784,281713808976379604833346034,15416364608281867225941056737026547,232516856266223181085028682709465124873189172698925900580763181456875706884598,15603942084877519253080916799491325371815714467742174019985490498414658170232655028735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 224524987525962144727455456084363601376473999003136929908784830575067506459083327113140790147063327986643763274701314794938432995340789204232575003449026411477184380117761177113444811924674140274443599035589076658392587825818860099264654107583755294901533240936647098545574183334588367901332150170205882373895408348204810969517525657889349916782160888011166805892443642313685483564631097043256291828703544089336251809592631726318710233046907329895881654000652129329237059880202955122669580086789540077779249367078484707627606755480981752886862766834178222944167896065701048714968192622687030501657800522887045040123283400796741430548217940489255080344211473684286112588563219376107268786478156386752958973766654087981207295091376497906264007637336384999784376234778423697175555744112741657104726652325782223643155816281110986475505265010477654474780775037781199043234657323302929073373241059855597082578991260556659209566207769148544685572768605224981751840495937820431684568975903175758793322321184539553566670598765762891709394250201237943666500999859130922184210902897194962787402373789034510692536951513651280493289767240421965787199452257468835776946320571888165401667011188711070613166353648678081820991599675084174601227650322213832950480608207702278660953600901824086381314277380901846924564533012694014567762821174053763127913511943594158257071298750071725730180863689428508540831230174930937047819582324276434978111550255209108936107722754561917077683620850766900421268447363413976074294006982931350040620806736175613509332315974460817853952509180413565203642213076974792964649106604854915535716867672152908469168857570977561439321550691494260400139606725885289450001767886371941686826513583320073600399780781011739609445220808428527737773871576929639456096812491239519397371411418043607177049868551342574194130326986795919039083651267650867201897524583597904062559783418344122821915874097346542919465508147452526272313976584362889322820108156501380395540790861020159430036829267668731762494129698642607253235508777356676481790599336808395090005599755321741124411011392378341925306596131411295877177456964555724171428234944926976394014498633683340900480383782389298148478834244712819578923336291363987449838864655914202215627905988362819030687585195612156220950733127812805767640664132944086805967747356777808543560619304355938659514133600447795952569979902543301236992426355497335065853412754970422757846362135575665365203974188424395130591792306016113826563481861238997242286831015332807432543166215836318854672120599407533950334706217424083507794862744547121139200911330707762915059602928227413810825083395158969555685724427080393185948635519551204465819591096894454568859008351736226603753955915979680172406857383064151767817200219859208267515838453716399910451860906970278584479911353142784849304344591960024682135787407741809175681823720947648798453402925895233087650039878013028648848327485797001196882244479610019098050843877141921450703252814512583494908882005627999022332560780799431085024262896397717426520290162726935243139380072243281778762527593845442644321194340889983124898948375320680294150380921815845965376957909971291411931744685822887524264238874793181751360236566919609396104688640960025299680223858933061468332840997640056772061407183682998642028656068421195344991936211356110388058481311273251443180216856161715136127157724579790612367797175762887425809224)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3109858921414614328486222701076,3464771155510409196017180741843133495653492181257996106844701170835996,51629113488064277680070758685637853813566439960850973958316592,461847149182795861154800178,229719520423795541232427571,32321794436768246932020,577748412356550435810774641731773496124248493688955501,696982703574088819461061451322748981093072,696982703574088819461061451322750323270353,84416120135606566349464066121175835346,10304702164991034994558149935932115,10142403264408420504685349713519320,3783433712218764044866278073054,193451598099274489729491679,769333742380969355556579016086507703425159118238491360,2139382856949714265776266060514,162184314905402554967696391214505009893,3070244840157428127491186434790,307104350925728376260305640,253902993706008952314042989545632244459,18256347678914321510836904764613356,6302382017585570233559831017700284963923454626460216304365,374784418923954293264589552,430393531643407235837731570,3464771155510752597747935677108118553087261241077642352534871189725940,2337464144601003531920529040117,1065605694123323202886403400936096342299163153603371769,374785747035486605189784315,10385851610443466391306522017342207,461828554846755158048350977,1822466577016127052733388956419,3464771155510286596371719218278477778840201390645594439205386184270598,51629113488051124165302112786805287448557531724230067442033416,10385851611655196043942966307627785,25975898278440523244299,1842265156787323341012868408076,285340734711847580704875277,299849025319003227543577358,36602663981590121456400,10142324031407546594694035724641043,28383405305944888504532023828899552012165572480139360611578024450045223702,229721881895328943919571735,1101550599175946048341196394358428996023211274939147034,3763488851832612035582506214172,3763488851832612105955277447966,379621450331966117467988767,276871169560024181851693856,3464771155511071362811497483970959001601945404190172053868063709963041,295005647258153567937766178,160191284663678515975019082395018634020,270826097595949486737204006,51629113488043816166493612739718519872279435099232680793580327,696978715159865347191085488674962249294632,34481364113432920647118142201963306,3464771155511071344838679091652879948219483300617998490428387431785259,307100808070002313457345325,290175847604243400470602542,28383405305942076117743311435962121485792971564695396899635006999405241135,20203696714369596246749858442814258,116070898748993955215156020,150905753736704127701821282953430936052896224912187,3773394791769709966293831426881,232516856266293938383619781095053040710394736705031875932346306276428057649988,19960089892662723320120210279310151,84416120086088964778120943507185509193,85080896313483610685433767993596617549,28383405305946696064599600657152844806712290417436517210698841438144930691,769333742381100047247859008707812533672002364066472863,25151445730569651220407800007074720,275661800874408003436159906,275666523384999464892769188,1911606725424771032469948113829,3080149578991026780494838080422,274510732585297806310147881850239230887,30587141486457203185341765692728233,257529684737870812538512298,1916655063575693999305181991629208116863917,483584496656866072398341038,276871759909884336914473906,17930907987841576446997820469453747,6302382017583473653136426606194960963223283463740312626100,6302382017583473680359682115489537253409742211388707021767,1257898212318245725861173306313,233350430349677100989064138,28383405305935446836218788265746561478535654928065516370226004281793029112,8578357880734573906079640916464137818662284630166694041697960793180727416784512145525236677583871]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5167763512113469475953235256601175060955459372618612978835684644851349607053696576424218575662870979803993851490082363913349362096546101946038293341882985943919492759127238843197523001031268556614779707895488302906915108062582051470665033537181333170578349608226916812021542038878020883207996003341707160652897907245365021978789646843095667069210715614841559742773050583377073610816831669934482404658862688371699105471642597878980423882281178599731783428236746338592783348260309036832832593460780484784834472321554357199552261971946221915547324229333619927444041529183500382794705821594136703447508616185261955588739196665248072161882075210812317363234720104398306595729467851844295548083066722247251960193699111840876921324780325352635723721500681900766231440431391784190719461368512252391126466628418146667662177377980047453263742623598562360720675406328282266784910539801382867279554554834982420958374459486978259536662044533572572062368472597595842973698249514966752985014026233798408423085878421360963820724642547830824554033006940085834116800400969123570583177085446512612646508995496596032217979066304461423704660124471835171571606315680246801748653936676805357205771368390286433422141590491213771108993098124047026054981196999110531359473900912524254256318240431117159283665396952999607150254522139749372153949748414608579653066815246868282324746205066714949705827026236231729175717824516923940562069167156644655218189342246534557690680942592259522647437529432421736501038220181293292311522610979177935432005495284791912427264204197194085583047774475927174638243490117361118700759558672155407723753291858386814909686401242085654171073923552551630172489114694369428325097048691639160658177226298849640235003707195580131474779354994150574016388130462098865027244127067915994580941732896042468860633397305540524154031576748010515789916843688188169733947006383642160576448030919101974409219375515919748878715556184893449991662013374477703632405231011651586354457746271179623694827792150379907287783135388172319588882878290952984336900162568309822582600568765309070878004373881337322919374292956806958284602580378279533126544380133995465824328693631026034456669552781455910730480900202718099212429587667087571531531971179515717616967009521139000567972424137375355678899988316475104682998072017567929598618013547635745568295429675833208639121349357832779144718511721971938216012559079634987515086100798087657551841403020018089316768609779227478346765219016231643258549442894608107471499638029002161917789900311842677107233437214952280028290816376228647362828870086171641625103793245711623043675070850146571322451338350621160342946390132338158772169137208991225504557387526688659865563707751667696598357181235666508815513051630863707371253265459438035157824933223637138801638862596317174403825722141037817431193920095357487823972713220560352843672280272979210073597994502002514858906884024157500392916248267814691481243955329542007451161823765884768406043225402759696672847138014320002089590310991718800947457896006176740233442949744590012888477677599307965669810621977917580958101214198976055016207759877870311879847405557081907616057051111977925872449641904582542371342345)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1911609144309427916661892883509,227305210955813391914640438,1328619227943643255510657656854475459175530,20852783346542314029146860440724620,3119720129029576518541408347356,93912810349218154745346717515900485573636629308638,3723878398533368230394339828959,3763488853161210035821708485856,2981070844629559877958497608937,1911609144309518004047871517935,1257898213499792219662293148992,459410260377623521054336379,162184639830051325739460424228714718639,460619481345123548574426551,422945697694054944958963606169131168931579703202381975346193606087,93912810349218155151004822780654734011814245672428,769333742380795106389615889614729615888109008058689016,769311450198712482188930271295078612382495326247167487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 78250262975847440489564052010637747527373013709498501989099594079607555216759121403970405950450567095331260759147163963904205643776456640975162953242619638220947268299896201894101915868868258988940834763126399283912367969080457301684258796283097852729506131418891927768401207289689304850619284044580126509377730384430938347346593622657356377896916244627215379197203595109396164988581034497757495684203563674432697077063503833257425931923835253103047990281064554567059794917385124848314180149568097025872622449892150820708954279979095736359451622291681021628177826625079839499593010752645787553764785090708571841516855212277244352693586513086987849663912955034838215874727553062453001103944005503366344003614108994325458301505133304967517158989954177767068106381870019330619886970275829360478112815581225318288154109579750026275297166602942574998278756617972712240512618007979705926629126830457078722189544859007177530648275016363105883541192789788277194964953514101948878276708376536590165095353876945075013424237565627445576082206939693604807929290954571556299199196866571672603169890483255440597075700944310803841875702818936936822310791772727734586600069186768438984398952895925612579645760219315759353596432034335583807652229076484472345931409202110285794049612664047290285829027164504831942120203665059153172283422141406339568014840997604637212662431315399902178155802705127982889954224132650125538797875189832623600344001691498634378209049716852509697799014975758490438551144954709911456526147103440457333483029628494151083060151845271866266986251838780996119412383373272833850645758770217821159339852850205179676728715628568907038031605514445936928687299518615723415129463330996427606464050466974980331050894233101527517777635651056584563088303488347426234386378277861463223226659782406457110701284345170049707515177845024368212766670020772406192823516535443925129913029123812109780991407976335666433059198557022638103792485585083920046719814675143290858284724505218495983079224553767666798069699926162444616913196639079137162894119890934231215846328791149506273051292552608522335283251086383439298032871674071386544956749027036720002659941749242053166271230580569201312872277801777920131668932478870933297634694131869487836677618375073246411665032370663266467955044558409217383809931295661107906847049260140702675161400657544767760369292693145105040061954877954396384684929409103748460567450592438858245412800857308445760780100141260289945647954472972864324274460664725854374358446004720590557550183403860915388291088109562131512544205079276597160693868345233783349128351525070911083446662958123409976406001991206070664883703111929237155639736042618519591667991659784703231874493337191169341927056437196413049034529875905245463072433429126469844379419389077212123500134880015644920972369285488020189038991087445203117178185225682454565372943471264911608313528582460617747847757960343576)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28383405305946696849372027111500339658156445761738514308957405904381912596,473913089847716669783811605,85080896392761338715454327031082395160,224886916450593578097124890,30507002271402862945360364774401563,696982702600533162111968560114199327712800,253902021709162212166837794,3070244840157428127488770418211,307093872184388361979373093,275668145617477685215929894,29856974723799454220641849069545000,3723878398533872686337485448746,3070237586159788581946303751723,691528879971449522330355999681588249732653,28383405305935446713616143802104886760974522235630135757304908336815285808,7601540085918316944759636296580810372331460348137475089971,139579116047406914187329197901857014482057622169147,3109815400085126236027799643709,374785747035486605189293630,3525789855851890215112350803521,232516856266223179477943450026843232345926550808600965909615223857393629865540,673062993057861315057548889270720220245764295223290251525241382471,3783299521305122741461758977611,85080896402679366139698865363563619916,12283131509670716548851082568070363324782750184417164416196342028296571528105705505658606701553243,3723878398533530359980925167197,3525783811222792113366019253857,1109328481019049873395005072994,34480769809114820478656978947843683,1236219568611255471001806895837006494341994658791728740,28042221911050895468134,85080409565427757056632295203404031591,232516856266300529040023884991506647632768471794900759096280477969514541852264,85080896402684210254710646885443741289,1257893376614985299336512185967,164843744313950219699689195809553655410,3783433712218764044851245459059,28383405305935446713616143802104886758318581579797658569523854742598592116,78947133806240480759652024212622389180420440734768463073126005,81960142639226087526293203135762069060157098628631549854852727,79549735572837602112980259997250325156373794137957360601900664,80554071850499471035193986304963551782950171009071606123964025,78143664784110985621881043166451807879166866518397416871011962,78947133806240480759652024212622389180427968015288813288662651,25560142391431280989570454024389540515274524208168012207355343627416605771768101283453,646734920140722018383069382349802612166088885933272098225475462782,28383405305935446713616143802104886760977362089925984445336710535878682239,422945697694054942035915610225571494772534816243196764229572208256,28383405305935446713616143802104886760978335764441296150067345746368341633,232516856266223179477943450026843232449385019397848922888011757678705944766083,177062676103968922126461313238255761294594867426731606432256634098201289827915248894617220,498096329327123034321233541,15603942084882709406767041084917217227701009901212890967562698929048808340387939001991,56377825827973983315600,295006385145924310243321489,290168910709783553533027987,299840317266700586930939541,295005647258153567938291350,218841106670827722264290968,19797543379889455050746396897715865,3367337155829698736953710192283,24015492194255642137883793501071005,227304768017763045266859678,461842574390338143584495264,103082768763280169992168649266826360992069530506491919712227467137560386736371831103908599899462248109,67968033801139283621440098515767463929682359396020,30993245275525609588985824818374326,51629113488043816166493618056630503011942631494480556875032247,1911606726310214734813867058872,1904778086533668733622983798479144198028577060115968744651633581402679914895484607,422945697694141747560691008525774105339393010175760803682370430658,28383405305946696309873719368261927519074733037999556260776393925044446923,2416686261453242209030447605452,162181069700058930071718311685028390605,51629113488062450803024096386299254332954486304399022330095311,162183990386848896540987624657358169810,1904778086532900286283312742619899759377895646414849562353665107536597546904528595,3464771155511071386758565581251916972419739755910498036573528926168797,1236242590072362033366382571112953186400325769807603429,411052931922660649335400166,51629113488058433279202311957523491195693979269383811531253482,4040782583748739252703300101868,28558900518836120564490359022724846,2085376634133427448864734889298414429513469,696982703330749432706229756585634296473343,3070215825937757376390993782529,513810151120622790387410690,31879288760580645824265,20642761757984904278805566072742508282835396575482026493596349770239556852742675965708,296219591114641966700996366,85080734143412214383964900943617304336,299839283294045014465423121,232516856266293945816713648653047254074029994232588500939662930509804053702422,1911609144309517997453217900311,85080734143412216745436372754591622938,3763492480381300654490329720607,2416677798529620899475105621793,233350725497602075847042850,2337507670653596743769121793827,63284893194465381913334214673109375763763660787782739767307547247891288647218914387908915541502794990062827415350,7725428439091249589858156086774497812364787863021847224312845476178500709740454668414087127407865787685480262,422945697694054942766711150174106749838105539473613997274312714058,299840317374745192787879755,2456330566888990515666221803343,31436566948994058135378,1792741509553738363145053382487,144901268014102835470890397018098181976,2297839180797813474023931684697,29856974723800044570495393638950746,127827493559316636837747900313945856711581744947414813527009217079815329982356018574862185,232516856266315340590202777641956257505077039351415553931556064998933701306219,20447085566742779805429023159232387,3464771155510752475016142448491416722088763693961779220885864729945994,127827493559316636837747900313945856702597894695039298353928232015449812252967864535033739,29856945013239101721368796059969420,1822452069758609631605758142349,3763488853161210035821440051086,28383405305935446713616147090617391591493421707732359335671598013958334355,16949807849846022768095921605087410016044853143,696981374102783361978372254567058719942553,3464771155509698109103829861672188321438680742439576603857156642154400,1904778086533479943238211561262462051914029836787848765890255737678438418720991139,13827463931362977752884127466519889262379870116,232516856266313693880245635089220523757159618062605706356209889063558027388861,127827493559316636837747900313945856711582476947271239328227618613339002762771431819192279,422945697694183651735547357193450637867750924178165150429771343836,942936749925456799483833129413025721303803449430517734,15603942084883593463947036611820671870186398758129243057587711952894680221066255378430,11463966107086756984969322942913835670849955839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 930785599695990965480711201484501788288238161655523469811858828535734771033727318925138534309225323762382741490044821861047482529426067964340421172094715691267204473507815175802566714150069226710752761156621902208800263973336378146413952469758265897172484543091112288148916421690829528619713030667000952325568746153044418695696413776278985468640172087246114677196471017309664343915288856174453902649697583689714011855998245896318935425478668155017245820629887565704494743416399942299540948643978694850520586188429941131038380058040468647987621015859776906742225696788723214006763227348577828350187935569213096205609906494516093113268314414961291339108163161268198290335924033312612234206081156093939916291109095458182250799669704813390300198880542342733146044834956351813959885691100016555528044893075989634873640560340791440092807960194959861273637379716392305468861755019747149719755134030702016974307233646664818095373140889599613857355896647554292744453229529981626525398061718488377300639882688051797166806311166713895853668316718954521395660349080722840969485897819014981140482338808075396774241493681521271615989998158666126145653581242888569826328461876519829653226305865873122616174014080177043050516418204810382521989577697755379127005567754815386030929124925429814059953806932325435655955139195576140141262145892785862081667075320476565711785386466536901112369813853368423148564553606327837029191527478139593355753130911036733107752728873817744437466317703259531811390646029904902338526916452469157214195812653616283767300324723455926740746773227771131328558603559141029269751413892231731734808630577602051940365960697843468958259670247441122131449456836676640599920261306690630103496923532885753616845193072981663374488110972928766594919471187232821281705887510105824246483486887937896677326568337294357144205072595557204152937384745938343253784823616859217709119633129741609193174882149732476534493842766166350013442429815915637255926353535498956719671039231820256477590056858426384174969895308813573068111027484718593986936184832755225265220951325837615168858657100864799244871007557843839325202537199148641982703809259835547758970491092035218294581839734095584853534440688710854510516100891617892330627288543236484217659494480680689088408687369702889916036297734377033893443202779478803829701538111791617560689332808585293044137710003282981211232525958727934633285978754524220779849417596700891575028475752061973388893604778537548579389266215901634616905327383616541066809096921681658982465857515814966269094600243660419157093201054716095518859628844506266304251214350616481606480644326503483849378224818851391659731935796370269187808319992389698538416603682497159336157279708911763610129323717405541456163790587719344312002489823591080223810440359910595518046415109682294333241813271633195019916123110190123699920030935861526210342512937392856484532038304034557158004452432560394593633532960756815233309158699470017718028112564112190952829048916690368079478099473516122513989327630693768806950813404970820261024607859067816469769767127822906725192305208548899901087437023408217882054975597399032507661459935770556128216835290373092453735248528434509228075083074109897430204038997430216512010169600864684570951796080736664184805186588044615807846812071660339095180567494440573414622132206986827120037401544527112689908136325801430762276)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3464771155511046854857290313982758760455204767515415746511039631173855,28383405305944084275326252261602929927183303283478918987792100211849668862,28383405305944084275326252261602929927183303283478918692644195032496843013,210649694711314534548513039592232612941549956557706892690255554823,422945697694054943862837378171619648991722114503939499868313856318,103025555505128337030660672633653078338,28383405305946495834990922252146759765648956325847871188736756278219221429,3464771155510752475015411653027701407126868076596547637912365860366842,164843744313964731090448220957220678139,47409478714566395179380347190111471962056572189476212972988927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 51038737661984349648510507455435951034386469208007432729504595830569572160293328111496170902419463598104785621879464283170346643728724831237270385699490859072063429248465567610935409659627128644060560009533746255087562379584825490662001911765634878641301016774344830385200768424317194515680102831544351086962010511593449480938051481063049585825060340721600706934766954875809214601696323726047001197509755946462410270160287278413429783281043372505413190825904410079781170680667863712126929355556906680120713303343623573799469578051113060024659751135153331833931764604081723930249481485841697821687129667778545217400034710958249319806443840116657366492345413658970734452692029914596950925152221419971242606343672842714004200982893285125035028898148423527111042414450873485114175993517756884029702462801746614153888514566187614484984629204125107735555434944285228197486345391338974396487242905326341866962155093282394751672959317281390876165423998028008386132970907359770682315008082419960548778280432825133441640021670745252609249226160305721439712400019079166306663182965445153227222680455294219148351157373759518287982452677454849962841789449177929385402391795501944837329000007722918904551722542297434563061667774650733567557578901020049795152981406010805285298601457488157212815765537725991546523506659383123539698081285728421766716825260602313938160467030574854718468240998795566864984364795613190114785478414976646815359828624319305487272770442690387269309450424624841094209116958939300488246879000454717488003959504074260877503646662490739639033951756566449213995329175854703657224771708308791291686378133369933666615300706891185196072117617230440456699936619740228212033082677332199053487746149418300798388076314732484424481513668981813475665457269482925461668735072477529731134427325388147797270769827437087595304300551430311966553171155002548060032712391456989952444681063628700139045556227362184451416569918305441909664924922526149289161775299015215779660973590638156226486837294905061997407027952406555570454461046872425971376697742772604821480585090304154451932994061564826110701102507095167554762205792080497623153950908166202898477875097830569466141038759844290361362410518540426018131157558401798663165906337087947293731958252624496021175330825267444046529832546924573310636219297010581868036420783827734494448669817413747558557944630678287890938034167640672741982441391568545202760766855620198655424321559123486179913970540063893302199096418674434234862508386174221008103223731369569649786810655326907007937135343932093140589123570035202883410835982978596939560828790986037896397679826550420065076284480723774939042014696601045761902134226008284770966985757639912176996703156697534022669244273042910415985015935528489003610919107239522622983195120785764487781259162687841800801103481875535461223016)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945697694219586774571571531098481500867398521124546508108835475,18821509671523283274818570535095459307858630802039762022491202615557845777462160304791,127827493559316636837747900313945856711582476947227671883983821022239412152578111722171063,28383405305946696800326182396290138458203271252841700600878298449332382393,2248670961509874850176664857702510758210244,85080896402679373814301015759250827984,2074446389646354356883417058697445433944789,92811063652820014647191202758181568354422818253527,84416120086088964778787467455942798041,84416120086088964778571294673829014234,939937018127372255671706914337405762911942410816269023,6302382017585971630610604046463021184411115517915030072032,1339498958034477301999706242413053505907426,128285755708496281140667175668836412157,422945697694195640068325980709348239275889014487969661721580415805,374789290035334453407755070,18421450109367996951436727599666511014476196672,8609045998098420575199168276534307601166084937,92816594901934209116331739754927001767789190687590,20447135090388537452740213529783147,28383405305944888798738238947090274521528407760485505469897808346328312757,422945697694222562755139666042445897327291414758462679291188947898,17525982824085045970497349838449609,232516856266315338580279544308942923603003732528442105434260556310064613600227,28383405305944888798738238947090274521528407760485505469897808346058992615,8578357880736456185231528049619858937803483266974946763317296658244323850018383600121689291009023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2649409491208517899530529074354112917964241104973170628187797456190563508392252684162717834735059245561809315253640904483416738189059071130681557809749187670105956163910924553111896090888749952730429720364572705362677591695572860281951962656912066085727065629814845263358460309047409554598189682031792944868251852773733729876756946902049330320003804213332283514577725812148750565835427177217938541561393668275873852451096619714865843264207328832095429008560095234574190915801196375062208973014153202503787779197402382126376432671638766991879078309605628499168707460524784793849302527427212123518814279286044740056395552688098580454560566101144853594641767131198723423880928360046211628566302138975982514207383385576521707497814704206808952594792582131342981770555375534308899660689652252689372845277356847271706085483682771012816815922273613230237136799104421351388554471843639976952356847160609016857194998175200923675893110253831726984352773561230075862203671722131288979166740284224024960356700501109721987406561765495895077885658086849507529640974832237888121888246250843180235748202965717688662792214856278947206263322268590743117073228674426957489799749005929567259467281088837049748924857893553840386974347673130675560798262322317271356358578952507137834011744867966475384681819665555444432207466295182689753071379879481265433563455131027243926426527690990654297188491812077536459054553310216402549881851170338904512018844369082650454853910656440379688414750210813274908205804256681262302845777928442487346302091532178668450453633821752928885419929515326892138986004308116431351774513691803805280299316279188513828531869256601572770354179224808991060733294560267449197246130100123408699280746018853820048849122631304496283382290140063530956809302118878252468687818856741387479261995031327518400682763528665413792953922790367351761993896859964573346154923813975699253795814437980284475799879330385479268521742049716973299569812163037509355843097273375578626518823347329081871806084084598826389409122049569214996543815354077364460183725150610435580171255245548372405404303466612057725117184549091930387251450270314066436165611796945050394598093622808170138797006759743238711742962557337046399503218304083472629882104127105436355389092234041562726251487181134777329053403129755337786736764544691209894242700670254946346469133216241221295760048435797399961370033412229414774400007990261064058734086614005839676444611546127601307679079173477321442076456864143971807167262481925944540298820664226314692332509758462846549979386963283983362258609468178806024479619684568771235409796873214804106544305363645088419471480342258616975620081550697335520251078298267679036692410908281824486173799057566297462344676619000682640333946842805866594191745705919154562493387814728409145668287130253367090618677613063024640238580669117273919908168741306141078639755207466920152020738964362889181)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20609394367217750816133990563392535,3464771155509698109106022381846031373384605468979215348930254271654942,18499667235662476670417514005670951,9220421119245622115292469123201756593450967826067097201714,769333742381051051903934386626766789551564242149944567,85080734143402544896157597950016793848,1241473706849006494244895249482318752296191,307093872184388356607847680,51629113488064279598158078302806715781265921937425606129724675,164843744313964731090448220957220678916,10385851600766894692003453246680326,30506011848044368562140501685611783,51629113488059163807100649673633768366978811385501364325690632,259945322245334287285595401,422945697694165704495663952047301407255412300660238079194000239883,2069085621009909281963020679366527894301970,4107749086650346772,51629113488043816166493608752034532517531521113787939384175893,2069085621009909318234927392527706673261846,2069085621334546745573624548785059595693335,252573928227026243896474920842174541081,2270532782551742315943942316384666376875290,252573441607734292372735902988023770398,252573928583635186298450881912705527073,3783299521305122723869572934947,28383405305943683153879257663424382509212594965684040668520610181288799529,2466271567593498765285663092011,2456330566888990515668637723949,127827493559316636837747900313945856708583474561503260367384713182541278651360279817039150,307100217017585012958997807,307100217558025772926381361,28383405305942879562224559093735875337997813469984559297173735081833639220,2456330567626860278617019788597,19797771191084108605591832894942518,1911609144309518004047603084617,459410260377588336681725271,3464771155510752475018334923960314897528713105533843295431698251754847,2337507665930653789154469850477,51629113488059527799716765478666147695882142731489314376232434,310731423766811961807875571,1260185640645902907242815131148271986925610843676159477,16530282385046878006776,3209211269972314835715104497606657821454838722318420043224848346091585730566827519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 694469351321814418640155901225668966478756181598561010581505175759836082306412397560526544297273413624214098648442805549577058328726080702484892920176810212588938079555057810320783338470916013726094139520748273822263867433854828915063145808692343741173460434643369139169855468774060216107154581530057830719482274411606693573253328565170553780202034568125838170838941004501647258179137456151607512357856018742475233223162725605275808482626767195530613082139834193758943123443835286095775182299763060937716619047712687062054940210241280377125760245924595372264210830262276829194780325335755037464235735163789151405862295501995631458846706418060848568777456809433411935451138906170237681787623476537209765799222015146240193696580902726186193609123527114064216261703672876751198542020763368735323726817175553408209716975653442404567272558433289265252468169739153048880111086880685814234836055954912498917851436220180791508077520381673088183137302196657599955039589290151516595760220137738954665215249948624319988547484923938820512661588375314264747119243717482078510117769241506118926860312023394213005963878472008057802866149313732063674367769635196269753910640744475038933417603516832729800944914952586182138687756422482545719756376311629983921471633304753994941874482775463116040440877910112439828921364626732258349219388867587697455870817432117653612456754345500956423486381749037692367754714977353639269226176034007580264656950504327373472053471721678176084456810724079871571244088581056523294509493940261525004620569672583673156823744784625170624358007670377331609167593894747565754792475458946291250624510831561125955930025354478358136283466356268379699815056646305422584665989097886299112563393707485120346372972502375916800982256762668804912800381238129709159096315113622217415794061345232000477080103997469333523815404320955597025563181683021046796472622362202365942886510566612241770234501473007065846574059065819312382446618923637530414297996286496448851265083179993147206394681698614261636587131077527816334590302884998977371017880169587211539200354920872300698059510261581882586385434472824897965534344057670253311216270396037207290065379600797230047800676724680222102716039139284509080206855245899590791032529125140836745242256600469463788312922829283725277192595943051805412771454082405167343770823917241295310363012201846846199101561089639172574099484558303534592330471634398944790063069079281228073239637246106134029255577521151689974163772387367758398966985651836422287408075303409637237776115382928215873937306240739867664421294775752256837869729893030478865535826648806764570037313344313041892180321139634444699116244679679030142027279399094232521432295554277261896074947588861325791944697421332333193507583277566250029574245355306437995040646564972996564595639680797946233077987892982164404573246750918715760349011015819958589086149103272337206446670546311730984659204119685093797132389065096780482803255576211024054959540463487647990778037107407629741)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568757984276022689637035027582944012510385947773152778,256315297474860923352919593,307095643396065411756535369,1399401280412273332758143188519150342188625,303468127941406178757717587,2248733440337309546491374829143192973848214,34236005278808103884856226199475498422199066036878467112837572068361219745,85080896432356078045114555475004665560,769333742381029245253157101253659405716837845725589248,3070273862641348310004315401991,20122259999118463997752442510651145,27747164064665387052812,26714002272551601188621,34831578539479455084302,153551437575069246501990159,374784861591768865961193232,295004613916182279050866449,1257898213499882300444222697234,1257898212318317783456016445205,2416692306082250199184358780694,15416433952269241792575318232870680,30994017786378045936772819428781849,422945697694141747560691008525773131793639182282470227885776678682,3464771155511071296948193350385424490674965279417402359156754781810459,28383405305944085182704302814092682382083739530345275993611197571994988316,8276074915343749669611879468183325,10142413177598518121249085675253534,3464771155511071362810766064015596737412732959857143797678545183682335,140908553385004486398664453036908523297,85080896432375420562882314982115389218,85080896432375420562882314983457566499,85080896313541645765621162123046727460,85080896392761338567880387636350824229,2519868378660266635596382577239075718119479022114986317734871404790157396614000422,2248712171553710565360928662068665895333671,1050908269402537828443061185261500811161384,2297547567324619540383126286022394935041336767827119387511132836327807044528418601,150905709058991146362525255839478331828855159172906,15603942084877519145232897987542218835766344550916698074195340457341767792544702476075,12583345796298848875997149568704389769539737610655751248925157709110717682657878306476473591213868,6302382017583473653136427742108938807448559991018594479918,1257898212762012445133373878064,422945697694177674559939766875272728640026341326535700569141260082,295005499630151183516184372,5709671413991545101721405305943557915154493238,4169535604341175888199298625336,760308233443901561984200600576387386350048853776805691,37487819466751491223357,25151911324185317986770918830911295,37488107697127642935105,927965859777074221672434328551730159240816696414154569,30507259828218931611970451105623883,30994037658707457686283865742520145,422945697694195640435307103586730014951835140195701266531189763922,170825352048625964995509380821403283285,46773717464514481059191273753346394406285044625260,3138931044100571780500984018766552178211934074235711270772,90623851764167396660668343803746264974259159543677,16993864823983908972181235327724694644591046540,3070293210325411388047329144718,140910825034691974669940311129026604972,30507259813711821812625897051369390,203122561411729269608820656,13631324353956535678575691408584625,422945697694198617512046011247115163138799869567754956964294799350,233349397223942375017852923,253902020031554090295268739841231433725,6228804268304439049250045601311548430370526245511955755007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 144621784387790988568573166492110903802233427173914422697779022312275961466710884870812175771146785770946933891054004857096534591418892099563485323749795794051793722616691074691137624170831598238400080828563082472668607036361318262309131916933921536735522125073669338451002680307764574062764168016061968313917210107841537369558015048843688551359943110358167064959510280672602404925626131530318525999515647123752855270983139229667276493757483911902986280628928703044374069500904832959902839916602555139719092731975053617966887225555024534356407976603319429354482700568559363356589506386114020091727781098720515775105287265399760498245137588100646495775604874338404863004297626508452467427602646997634725437904476668339333247221630574805818656008610176606554701707785008584167061740572315296320488820662361558858382936847132160842232282736894335008703536638526506740243621080348913617473283167981320409781827992617902657125472182366091358298848031773718097915284744528156145571977696974910024803634327358112573277007380819720196715356377044515812009789923519288812022796078687502301703163111796353366954531208802933981259602350000112910512112384484062273949927443898970571945507781527993742926501413381224525404689171050647247902143542755912091308391067016704862668700405040026014323210529525582216019852173102438598168230602378228464704554388659460411547145643570092989734391485282975289008663718584273007209448122175540444007875980506974609980183005011832900901271014052495186182817486742730576874625750520368491413396644147790499429110570460681054025521062804500612852425819543931618427696787045329585926464929542593658197801825223952267496714243394751571541326702551779033144313034748824667327187792326197419022498560083623353808196252325658771570408515507253472988755495419954024008856128321480231121772940547233853974762643276887040203090839078602268354733188263549360549903271251296188665390922217995927586448702807198517027923853337938169549181844062911610500457014820076591303198941940043536922839537682297507710696416776176837343208971743185203948476505957305968630399457474627757641839955815428760757051988876519920299456907214166377365780413017989437167943288642129027180728941057394415371213164794995734524968109001865874873562135112087113534230818499014915704545426838872551837260154834438972119926886066199621710767394759363463086415731041057195267498235283574904121818750358949733138907843992202111882838464028285029920398242528735478720780532351960424528380309765164123251664549247550930289082889509865082210029325276827340544900586654376692960971429906179024740033702863834631092686056649888927533476753823330139943356374527785400847894896417502281333496419851438109675474333255144013436164564401118127561023497219277140538177478493502560428427712998912528281981786520783120233305447952632868932983249527753375519474833144232089791629109612181745570083845191071813428626649419658139275291054399930321786254204426529072426185814451637964347265054622403103552323926308461837873004942782196631236568544385903710311309511021)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [760352083533256719879155957191351126754212423844769805,422945697694177669444193403483874235692216180708729378689242607769,2268149173217337386396398956698,252571494337873805696006012978543308959,2069085621009909281962577903452367049601187,2069085621009354647347834815073952601092262,3464771155510850647525881815051214845235203787196726039038507918012588,37488107906035926085805,37192960029470453772463,85080896402679373814427116548817989809,3773396000990839734438347649203,85080896402679373814427116549086621877,270825064271948609182183607,10304702155318891090317716774367416,15603942084877519226120970534099734531309743553842937278673901177269825060203608649917,20852704107498286742609279648051409,297428074212398826846367955,189996297818210020586630837362620656377682108280104710378050750113595879671603739736453371,3525783811222792113367361433852,76734430544409790058003468433990717315016251138179983305027838,232516856266270905939886767085005489363250881267637166007969903471024936825088,2169089789344289188200529375489,232516856266300529240891107594786238464433867903830693983514183782913516744969,4468072241212076299,286550102550648480237826316,2476177510334555939558418133261,37488252056408374030607,299846662153944840078635281,299836627053095747364761994,5665069922265012629195708573537546341639795089,769333742380795123673880309890256777819385211733651916,307103759873319880445735374,3464771155510703509995026570242238181190078877425964295018331024110031,83313354901973247447468714777621454201168161812945,232516856266223179477943450026843232384048811107104390008318490896011293307346,51629113488063912304650536924166783329418308876104736037384693,70273907758993046458918298576575979229447264815613440176980164195865171902084931447959114663832564223]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19829481530223919337918722337201172616660400632762498097274553784816791136413848355930155769714418855854638152066244864831098743849706463744381546334102582863870262935614814350440844621378262529492307925127073233377842062401045892020295995009149632735488793766005595298768634820255446429352678228109559663105327953622380793318079157040434940301525658930237044279564426515522544806815221300908419750503025453276396633881418765688244881681643134363220368945394822035432044687126149854879247526841511534713845819763130639007312081336309533877585269570705010181371678844621106599438944554977253533932593372275192730440508663283984893025198901558638719718806392290837290401766039310905645254759945414814296953289841597712154288306840697783930910176205485958057221846455906996160953520529407861453312074280828839799058292980326188916944702616296505130265391142634565130228498569356583551384736435940328251398410012419228691330740098345758590281331025008518113438607156213011237953503558662284850522558670150195852068645253533161885908335083306582383727154171548935635575748484317884643540786150499177674907552846067147693891808618746167508566335427504453393707757241583053042164991472300963821464847987541488867823379053536468622866838137111758606459610927100363933179853320135276770617390617066702991585460628796385688057627791282567687694358554728814702637367334280306084109214728280575264892379786068561051453583920786418844519015168172768973316773478243290333860084944351885027881566230306238727431950301833295197134682859623941362633984948450406941043229789962108829341335071310894387374335595046915331573532093322101384932362855533449285366522198013890669200840440998932583926461698527693050357831188987652404133695599837966787051202507530486980451081316234712269322907162665226118951875536360273029924960797707560545894355001834270171417286066154997240557126108018786687356135096046174097089057155138748835880055764396605598922542792606578434105693949513937096037369837908016418045649863621885024816362894281929940106578956378524071199034121461029100770545860032875160388465199423620863523942955124680371861238659348316466826377711015863709718934348252674572188500807704567392978587446522774126713467678402515146706276369753963560113850430202021623259564185525822767750342689860065072112699270069264649309369741857532712095714687647223575633409104462287524446959336375413427404135819738623464085612678466545415294585304404822680749151989641590592465593551149051122028005900076986520956865378375483770648584625377745881731781625775034839343752959394287380431302999792940308956066978599485779644016929183900228111366591876803067138146161605576862541097279792316823524376646152861125380563018420823316097258655724513908589557394783825548998697042562353197555570841977876415103735783553533160421029315164418441077629678994816215987908256186942169918807090368154979171951559232043778428113534364607300736902980238405927798)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422945697694177669444193403487862406675305462496524481389234205204,696982703330828668123036808334367241253398,33060384707474399080994,307102579281661762995991173,1495585109891330558036041609867,2248670961509864946656350574660313175962254,12283131509670716548851082568070363324782750184417164282429990437738211773123744612034735397712528,2003751407859321850149647224732579010065042,37486918601672763355828,4080405129848008171100676272821,36749859820935689581240,11463966107082294280437831728015195992875578173,208709403989753979929376268988227957566,3723878398533872721526152508224,1911609144309572031849968481089,19311151792740029461037665420948292,1101550599175946048341196533011340173444645951165182789,5688452251507738950586626761106128988207601766541991133697828710645886699555749761138312394246423074486072140,1140438962905641334291501428208391619198092759370609490,422945697694222577006609449023358109671252505020610947429749732188,232516856266315337978560596915027328509017377298242780487013295030772113847152,28383405305946696702249447781284456201416208113495505284584864186472575987,147561995675193791893482961208871531510,422945697694195640435084096134744708740215943161536333267521483772,51629113488060260156248975586171146762904509882441344318878718,577178715886418113692707796806582042571775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 49942399760986410843519114229448664657885797630212351268323246988875536808005433194993153806722946756419707586090661181712521893626493383755931757993423307280736145643944483992739710846629259203269607520417040004235179466212631852937382890276510860418114673381380322604324573519571025936114094701878307472876463920770692835601740443002012198309768950153960669548856954729639409756935190273363562940549602356717951492703737383471344642618861489044192888901266704446629958919620789420764501930057495131615031141234423222365850283887256609292676982758234949958536074112020854051177950167087587458840820559505703304780399948168581593918374736336914412488572457510479298761152525733060384498867692332839261944349164859242559808423119759547613956072920059350427865655239572651664835810886158856229764322448685422395195659361676751761870749188808476525072796266356291850968235851990634161708547214319054192324911008993061208476251710903085117895221296324399553844631699166789873932028537207801218454049697238681806503409045263808941054240712275240358699165884953547188419314533137585001106388556901291539887038325746926170834653131880503277287705933285070837902159490562253300478951861255947528410314997483866405328535990666422607514695277039172924705178365787330453388062616864186474502947047771357883923909046540952629307389688479697664032685122767103037681081393282106194741495049489434406674157866990626064265412916308165424894035960317309151626499586190582560227513020857913019091767952124035176764638752880179658859515843764447835321932701120276501614428936006769895644965894126123182549817701082186897717189620236872839144801846549473685391447109615860989809346733713075587465748395099455760633292340633929540862460250465276495906406814275164166928351008799840573491561828800405838501013283367451379746114843466929644611950758035102472603920947909225243318078662598351084779584220861507907110947437610227871663565314436203192502055735941293405646553337977126484199810093625795822572311901452770407003173359704455102508603828248816024765884779873399663729487179584515049952148373894901418850964130451910197995591448417377237590306382079992774791804584835249861068367015984752644517080973989672417445673248772867373943116807041993102048529035837625300828896946944452712239331808243315351652308004656835735405194271841542741408267729665667077382480313528729598110060269666301818379729818570438155814325134190342273774465720811254573781235541028363721285001167517701072693492569060147629242926855552545894062415949385034514373678706575935983146644259178283891779300283046119552106952928827294751171479490646793061324900181571979342781410952650013145773285283710082183976075326865760118974871883253684906363055333824099509964174808117734610357794275734899278585492919618602003653686163715009268806661314291546648427550634399509756153860887100940876679673586688280642005702083996889338893168642110195318686965)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [276871759909884330202280960,1904778086533587860372231870603534687279568761232518371507384968695449234856915975,16949949417947974538078583248573044736556184592,10304702155311659426191274623153169,6302382017585971652417919437746286747665312761786010416231,1372178030014690700431265479841058195190894,1001911596980225380468667250389038479324272,299849024039714813166466169,2159197151871067814095174743164,28383405305944888823258168331739959969912389232160921845173272934220543171,36601366958072785515717,299838989010817768354100423,167502200929480525285523491353893483725,249914985576535874030866143798283744518,760352083533256719879155957175627859903465766158873867,51629113488060991263879564214120377341934311797346822348584228,25385530366486105666854,307104351340303661748008239,3464771155511095894714963397846448654294179058914360897138758694712638,1383072382911007831883898198987164827956546,51629113488060991263879564214120218869892361611312855951062343,336095397918854265183122771,28383405305946696849372027111366665861375685644291391363237901305600783700,295005647204103772118824279,28383405305946696800314203927933894077557241731466216900451122930450675037,295005056854223827994555743,51629113488064279642563558745686177160765973248107081799284064,139218647145058385238069830888149735989216531953000,90623093195822699964825877256091596195513293518206,1350356088408964166089430329476352530724233,51629113488059893175126098203989961289707239161135523063117229,232516856266313694081137410551344690128391889911965085394483145058866464994760,257528356446170323578828234,1047162827238329530508047126191050180480143926441038659358012399298569059354003757550922020351]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 51930549892341360005194336563853352828991544114240661222306236656964500241168069698338944671796948294845510083324735868137591774902751252955923569315062363689445424203093179957057097985482177197765576441867064922315338892822972864499542333866263538291370961649852682078092225600759991959134951757262758749833698135022489075192430258388091494269245376637016338763862727418298027333682261087088055087387233261503248606288562597482764895310286311720249240221868277966721419700804965796909756429329524869301633939254347661011087432747843625377590485174074801108035571092480560818602937414070696685037357622745404972254994367922961098124429674995824686424319830139718566151023346750859782108523720385234634833624339622433366967531633781979567247854913538657000030427525892911432748780162851736070248514206100457555925370208847851833419191804116754553292063635917679500050870214866879954789441182388366593852444119423761894001773143827866981735536097581017480924779753647512955260341888413271730493560257333116353671819655239020888965994822930347565537342759193123133575055243776356811498867511686721133393687845581979091018837514827129820212744138633109090198759081622808087461427171309391365871557270636796004657324468253326532533198794733333757940880910836159698013351271682715917624426339169407156589234851259333397440999800415351881672773797229790265130455106504710547642964471690680341100066705539072268803416731947507997923137493961116138599671989553370792918903359298546528586000176786473298413566242687088443561872271675632319839771297078145844281538472194618406177881814692131233655583070917300609404348987503954360138350583533296730736933186311382625626536109151089920098938336453565409161490735540166480482421306036811563842643490041661515519092308761585460720189939784484723891666531784076151586776436260155779016074596659837313695009426623218114582727851205914094425959604606780052760604806820884237728242349595856923050522769169998409970408121481986917666008232653811032130969756886928150748102919635320207032513502762862025013084541216104597039463427285979313536704613689466473144014867402199142816360377457686278958778347322936392152219898251440098127444058742571508121484427046118178241375766970915902581611488910803292342660978942796496827988757203630808866870554139158563150918839096029034366260747947501332248347226201232447883390466365123528615793110573979949160654699597791912119020267322250531916147863730722805638371152466964829995327722709000373057449079842505527091839147276271968052426323035517050226413046651232151438132120301728174444255257011258546740831579986260530317980321036609720690895123495273431651857548556758384984926318690940059976501907505115306392958119603239736811765194996871715601320972539809125115089859038058107764247543397762493297497028778264847002635456707681685588378189853444949764323241535312029541633913774667378877387650109252318107245434930478)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15603942084883593477428661677107962675096749125165207741723183107532780639120856102401,2971186666981141018193452119651,28383405305935446762659002304317738866797741065736175498070466972364813930,1633520199447943741531267661533531899836014,1633520203991243121339380123845104565630578,251482546468226288100488820,1383072381612913844063028620911969246721658,1904778086533453034307810461166462232373149068568975427493560194991356777680582268,166173459780896683451999504693614687869,51629113488060991264048351578948328703639493871208593757025918,70455412472758985807693058785398699647,295006385127916516320360064,299841055046156223384368815,17525824338744469515425761043166957,696982703574019445251131924333493733603054,1911605516498951404646633879359,422945697694186644890722204921038955158794455986289969652964243266,769333742381034689771027836252149415459989390108637029,2069085621009077348776968584234575009331051,422945697694222577371984749459744736271627546521881851416503105391,3464771155511071353831299067574228879537172861107256126810611601094514,147559724025512351499067132704340129652,696982703574019445251131924344488849880950,6081624808428453136154192464262178445004385474464329643897,11329791356830734733852453841483261337099024250,1383072382911384221271742490226962311395195,11463966107086756984995919310567024353373271933,422945697694177673463813538877095539987262716789323438027020416895,28383405305942678719488953181463989901481437510930211703214384456056682369,28383405305943281321255550302817318137265578649267420334861179241778362244,9367753207391080946287206259965093421735053970534175586182,1143524561449106560826074982905895193082764786770098055,232516856266315340790873861772476858506119316780887479062011039027410797049771,422945697694222577005895716280666026780177195358086348934597031853,15603942084883703676138254625167662709380448106520295387106093099445964299775948601265,6228780318677955650416287410344573831590514807376185210814,15603942084883703891888585261037445225307504647455481703872164126250975223390135891954,422945697694222578468111091798778898609952753741237546150377797620,8578357880735909750348085920843824985153157356380277841526876169343318888182375518098730648319990,232516856266315339383748590385508255164572131673654020517722862390838644422653,316485544797269704508754193838126038181519728432655801191022399337679629894377839002642510994352902556409491722319871]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 76742755124261574871382544067336834843226184971386333343398584401076517941129958226072230023340622813473089855931811279329212843142026340084362339925545500672217087470607175596074677518735147033207762925705176211883146004014461181640877838312774744536352569637057218500968995314174257555736480277482629738682338326351261252409440606914947914553870608077818446800389272765854379109664539864943160550018377950084898806955867735594441153339840544271105920029716854465496038719284213675717926405395787886132510331250491722509676443741223577620119449604005239326583048883613192485079988008268958658388213422851734890517510194481216255030872515663394189954988228294246908576676121946369271976737887315892241861780059192492198927614903173557413264626771438270089336033382698896738037025276544508772698217338900891370647409428269963910631900397388692069317480338789893159446832568982832719568447744998098674385359466129041576026309899654150929043880033170078862268789050965516542832364071895092959743622652748471638988263017048982597506993123471687112684929217427269106877553398926509091707235542025668590368190563098395763422283790371219540523051070173420852256828071331871040593786615753029557679267868578547074133701981998010962188536922893843725581182457420088516406362275229909692982090472595578829107310075251638975012352096451881848612133936994752817644252281857500497935901324557495118245353750807417407644876530975289907147871744207153502394654072750078710232100539185049661332041966000743998356733100659750217006410292045151781650194133521869650773734535171982363290725717134253684534265834769451144421664746615017891755696877306851831710530964821065711529755388700566800541462810881051892387834966712174567664842515515692007002104511823334907955358723015250020346216581439327568389130954756411224820212321366497598224844582897443848235726043971274004918173476865051268060248208352260471428591377489545005338399979950064536552706104826431474159405518766335543074644786925800823854792858482984145258346853238093983492370975139523281138626458074324829447337053890593697380190702202107433868157024430260915870709836617411864434082429279837392003582884931794711453488251233455267774481982952116842026667676425552834337463299273081682035400326287119716709175282707263890974150798428189302845740791609445491660840704588578470099218797390568465896866213754442776308232656305313045041925083168530637861854667807473966110231954872700803521378780345730261121944796872243352283896076284586636650677311007488980269877100640214492082671399088625700982386323834654405026904074846967638717457199205502336335768374824484934033772572782738120855087399568785434341595987649424311037491078966127706983587905627451472080208499607168729598472536708056306535973546613519406918446849290861114759650433751697364151684288975680100270636456834901846123363892421720476733807491066256865909530242607739841822310786522409902236762129231316908015165947000083980168)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3464771155511071362810766064015596737412732953812071923662653042178074,25477222166724803548076349318740043,28383405305946696530586001961835702813252946775934463846790893915128707176,1047162827238270233196787576009825324389235512619439377994895994757300063859288901945394968711,290167877674017455007479946,11330085396689616315245865316284942281680435379,2139382854588531024342248765720,3464771155511071374770232713392752508451604590734103548837187930536408,28383405305941674383211293504794232162222288575715378755204473106934249946,28383405305946696064599602849494509231700513896386519719302598948552423902,127827493559359159325779764664825973205409444472086428171152458412672140190339143671298527,783580255519174073737528561988520609425048382939548562708520711735116830059645080267745904289781884669686787479620486698049569365534918533724671]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 258881593821495111013298083405747208408977745711618019574040915494673369479776591078331425618672428480459946450379466611390396739074905427131323603011305261793096722218848686588037329907217968663485573923416311230747547946281904028620742699982606245753108874271725884662722073824096520190945562344145656463230755473737381572784432542393934499137897046160123864485120590429648520051449488678940148476469267133789318176127609267180700626261588138888291655376077921739112710911738761179422301123333628358897311674046870388491057047742781969878785607092191736650199800449218095777077640768514087018359938726172553500931324368621037640572325285507081598916332680538168443436707561769844958330821379876288443340862959271011524076849991998620952869857306945442841233894488033691712016377799658955887298546910214476939639261510454205431399552860363018050082168614082795790699424133390413925226732823485624874147851907705246486694984017112285200679666908319709922813571594650442271493650696914369136688325038829924497273159715468939952199929923879220157556251345141272951789256699798841000372762833536364979552007704524176606515067025552039168676271155410285716433958951263017108718162481281423719155299631027599039906893911385787379277132854764282320937514058408308686779997588541174458004198623546717829232646173628964187787076668666638745891558296628294543944277947442908522391367939965068241645773544348558069606878901971952869693607424759173771742275791329679746107541109116309768076472538814876972486808426714432953870716304196558670230414629982521764847866352677668431846757309719747799144663985616280058094438228092515412855961190948684284252902743221920244186864377946210759087738587258591988755745708145194669268911095865221966116337957068880808239351026053729333277776061727932031425682184196441204206914301547932646284675201215225511140713920354958991028548405684702326963085502854372488095051730646383274932416899764707031477071155886392648243016620884840044081243557356452433807462216024016519230188959152380820853709191218351976415255509854326219846867183271135182758838185146305199099366408661702254799975886969667739899182074699535115386940669309750954610883077197860116249591582770516200525198515157143280474297891471095143964324000797912709728164952611285105208953580373662401397360708743584133734079930049810656114890162208309828674598613301905530108617110562222105207378721063304751307570759804959831656518816442315131483788566548497361920476821833941078035359350725141028381283893117051400342503782968252768251478216801885345652997803464478322734409090889066240304417741391623584315368758031434220636411519248222583561755132289636723987573827588414309723552991848581595946571651525042757669778183512614993264005956849835411046892465807290375303659509226149241864785842656773143261987065592136)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51629113488064277680081649050688478964990506367152913605442199,2545481593268521492477627185816,307094609261429806153415408,151546921076557315087465407751392017137,379621155166037741365803762,460619185080217896071117556,6302382017585971592498979356995826792592681053838284405504,316485544797269705602513071717654889570391586499191900271603601724325604943940840484663443266224615031010539259804441,232516856266315340590202783629363625458338334237316791637078708564309839690522,253903156500131495727346915529798859551,51026462645684310648121572889968000561151979801705371777022754,6302382017585971630634531042823085422517722657911723506467,264781025523790604961168165,3464771155510458235874488450286600962758360991151871978554205084039986,422945697694222578466505307471403498118145007420038001150031281030,422945697694222578466505285692002624913103571777883933432407112599,769333742381100023985476656437134383384616289605237758,162184964378319169082536024471851645951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 15276312664244370710579538114714945326813699691723557702265960938647662405875946192874232831636961415543284615393197025611867488234348686545277398778453519908360863272891933904712545844449939327463715898757011415624251293448643600872301234263401516864328736031966604005781661264785339661219209796493154368629457143430701435941875752316384040507499653258522011230115700504277864541262438559411436616846756065449320197748766831577235327061027331723865405357682130598711733293503108738226494061323192617239633076083960959099971319900932386245615336546901298708053425969019278089860461268023100334585799174526379630093204695562712617344463540771673675793258838621821966401126844338580122632799948135496243478849265737169094306020296994518185219961491507516176851887615126085314567529027239439903645480666271253735404212282825774129026161434601503674353270228052784460103971925275863502703780090130167334584984765370165191464232878023291388702567376965116004659423666655904083263657104388697972538132406055071171023971894605466258353557843525928344605748159948883952956297215196061774020228479221660350658029530670004277452803729639166542220159681709646314473123148781072280900780591503475461043785521005869670943303479739638800457787275910749537843893802952306845307784807906974972511337217355899138931351312602512009024093562954332404331521518636184298845959905891470137620020521254255526046297149698014693255692635876861268685162894609114701266171360059147352199210763213142109248548459339962674334148266529455962885466492882479626153954239083990300511493831694006762292615370077175493125110465666534218013857424757786246499541368026951942920000649094441694821696289356217000550123115925012992497693723167621044267981258086141338839921880828905307926869406502928557715069907031131468029078113309226294896928644055364067299111389409471850193231382584511432828378507615365744464660635407783886192885793426703840302881014243766412176807319540373498288931763039642014181284572967906586262623525283262789794563722405744329400472289990951634943476037066023560040291095043559420754835276875466947353060512605958981174250181562456275685479297295078947253241349462750566147173611458590612827237880468587600982005281922040140353490923613521930745260501529668107595791787031936096346221540148381375184497366871325228254679065056568479030931520009265428134385559593216316780847045513654974178336389791466169744635638731282068644743151295450572057131292235037770816569319160017550981087603130080725712455840641598649552233423795026442607585302724627036793563426566334341867714902286562113124144288513653549490619119365951576420428461660996076894709948377086010315838021901341934610705425448312097477444799836231123499562907882257439505390573391750610754755061761955973477626863029323161442945579507526388644210229448791835324)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [19797969284462789194645507846355969,6302382017584856522587896824136098739508955480375638604804,299847253152257348770446354,9342853169199761673646197935461882412682695573532304981019,1361291651836667374627295466815746541370403,15603942084883151698249430149633836711552488685409732586336443961068200770284614827064,1140461618768244000989230022403691457320455747999087674,122303661740750168514241605513676733547,299839284158722947706993795,28383405305946495540623070168078324997842144953324181868998302158198160530,164842852076133238594807280032917732702,252573928227026243896456886648697666932,6228816240928260577163277940669921941433115508206428667309,6081612850422056342247386377028949552085600110872645418421,6302382017583473696693235727625241932047491505374113807859,15603942084883593517855411414416871429211151650052146442736402278642585138056790785535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 558504623394578473656842560958968652610061971102280389022042524586917090182570066770128391349276930400671207350938663781639649175604029766515116753981713592128178246195576240949703927761808067850822046350714308305638925458549302327876850870975643118098264383917026416935336286738060585928978113978874875667272563485863360254463299524204347806046543174856180261772992098608767803346444850865882134824184315530127240281576393114951082189350846396641277883026777982466006006841661296447587081524552837008678197125888735539752118154558036586016208933757821660668821371690472723303797803286941591377654076108269828815799331519664570518590593159857862762770712802582910839771851240262641293683590138116090346929456097497519222439258247939630916497795989874686431490183573445401797204975079899921711052083195595829544543089928891095134551186435983072757736876915916814578656839009055978488594846174193022724839297756331794848150290800154447939137289399333175960220276793059326485898086462834485334883873641054979532570074901560679114144834748724580233830292507152860499556383545083916848678525510674583024342628495305120342536869267306991588266500350748760541850025767998163561896627838146061257020748990515523394311035856004346987226232338826562400493526647578593187093623876211995478855758641306455316401506014813148309790174844931493361930223342463090779865690198750594658097721197582465938518731748148336759211745221555670182503397870652495260317632185398510368975407021223019923395365452326042676830132598017110552275311735575430842902425500691796589369795553938731419554804370149912759280645880873743395102685049204030182752668695808278964166883784493626940172160317700225726244440439664365829770409202639504960393685698072811895718172655969453768003256341017259302987752747027634851163962286502808445199982315122059645061308412821272750551531709757241485931510610582296608188706792469531855107717605466813055871195342910757849408207944456403376801464300940855680876136524148922807656762335406558553028189073867967793191570847663721647989559105447549957762682240380836458433855511821115444369483060022682268069658633457405281280187931407189626564854562026684644916579088251570492374640494698951326478900479255529542716247711076188466336474099883677860048874222187227033759935579908418547362370932953684395855593863060505336225325122084239672138238925311918930717619838825823666225324167956540507281250868918211317024753747891391647729684011661310675525164926193432081308531935485583138908306756171753402285213932659669033235594583085241089081573170755711378920069483689240447961399007950222294989994484154261776975483849229011892316047948476033710796512936957096764594997803996924292258475004671543242173243528929528162886627479262169107014199402266637062267958325081249821346692900651847357383397113249799000301264)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422945697694219582753524188451817519850186628263450532789769453060,1383056425359871680457920214349379871260169,232516856266313690665315180661485459903026119374248482370083251333373059546650,28383405305946495736875289772847656823309655829893619065050952431262482043,76536653162098332520545062955584566314519296621409833271934591,6302382017583473696693235727694566574247472800768464764651,344690774025754932828217370419666486689088877659115282867402563880558131592943,51629113488059529405430311464021388236982468435709447164903158,3464771155510752582773023901136484319983506095851208033520310397157131,28383405305946495736890255549613925269192061552677113488889186981309562653,11330085368774854392482895059872447069932994334,9220433117446525477251872376545014041155421592983560437545,1047162827238329529602427159659887689811939740851927035843553496965485508217379124419162259258,27451854001304628019004,1904778086533533920725611488612846785567662500683792672778886000118576311946690368,51629113488043816523332765817857634875030693235230107074543490,1556482498520780732738043079847553446155500096818818529591497126152040412575688402701226065814,15416493386689754300513593473187738,8578357880736395506503085390159059066838523586443729546366109797207513659259909841277903359721431,51629113488060989301397655848350516457823399038588560716054513,57424068669075059138761371120349898514226347387962438417348051265516478821741006802472815608257325040918314827775]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 62145554996400827321684676645119260117878838260520825722150573131671619935553860730752912159218924264953284667187702050426174049527139196693797248897662087937584838168405535073667044339025037745252628421826562623391185517170831996076832948244622528147313691627162989348587880994837913219189673421802456596101257124454684185503157356960035935896485318202793731785769629882158111113614854295078986982376268754309671122958237425487668728745451293664162010702703757262228692404650159621186009155828392646836056007008094752283016634694875096022964135440395722691482207167077595836637617519464529138176818099591907526100089186238226854552534384378427857452754508347651433456370872524381129014976667406574394371898296572263166577687287353705022112524506457261094495878746211191826242069927401092899906046400486625529839374151398790973823316466394444250978789201362089373813444264438906176852551745331638989137123149047379506512087546318441793149088617313274651086429013699675862615121175171363940089391406946646629382410230493519161224279542892703902570989903267018634975269859975690363244240790152204146456819524349490564805436451896424423293947771755257384106051648393333374445789789113732161158299016431326207551075503280018679917873623155956776483738083463271750210956108167261448917456410925211751684443366687780449078107402113671237120616426703752580763922857489008036285985950412267462610985925006172048104150022356279901319760803528426365792570871697552809100108291627187958476946654251889165458247144932000325989986448872859309753536517590622819290764887370042034257406117567371448481727434325184911463877319935331737637381844583409784042177075408255110712736840747121156372295974561211280581166317864361398740715331497961773517783064830025947375656562064473609017651774271668495292160612262708273199108404045009340739873183551996637355800102302416648841414846107177543047604235652555330473850495177013841829067484199893075028508958802950081743546741458675878099292019643275218681855763003116170202621241776716444461556503172858589315508517351398922091721136817699226194880835374597491933837715203199215786024996053099756079131206949481397280320577820847662657495044023391612510853424008557915096674931055531914336420797596560517671161698225088789668892798940310475071212625220348093030272053601610766446055621943730822540448496421699724311131805074785633032961373934687389775811165183530830669703706947552575665168868839376845382690960872852663494631396495735734668311666977307443583708191010822835022713105123768601570800286998960124572408005556677950746750661902309228251981884719577146105905178030706980917451748010624820543850148045858806651479480468849590899855655142712604076510766190086654666701450972975330338557869922169771490679903599595599139321032282755112156463435842298835594248912914875088)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [232516856266313693879191257205383051695268648668785800921558416749444881694810,3464771155511046842882111273151675629832656585623839557256733869719677,168832077992080899626342315476630552704,127827493559366397656546284138169884010246550396947411286548817007616072226105425957142671,1904778086533641780265365770521201116726323164609156106572001022011658502479265957,1383072381937452170909356969264555717214416,127827493559348299951869602174321055397963247918758543402989223184433548701391987670434016,93912810349218154745346700590496235006291512902108,422945697694222575909769488282488838127413570820874084192647627231,6302382017585971396492347920870001154663241383127994319329,3464771155510654458161077917824379655427927081209401896345358791590370,296214868243694371239444966,1822459324789465032247671538152,24340010752750362258767647353651691,3464771155510875137518962605819983257399836722105065535935065706185197,2129514395926921918788456301038,232516856266315337978560528069165735781737833473680233095627630100004543906287,24795018356953785483761,83085918475215905487503445102160298484,139216506197295410277005617969200617221144828428789,36159672096968040825335,167502200493724422088366026000025698809,1383031171488562557088055237705623563321851,232516856266223179477943450026843232258806288778511071761404599120897442464253,229723357652880235920867838,89160208999414404017862446824713339685314492580351]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1867226160192091527747400718820589611508237679785938118165046695809646042788697686938739811974184170988243467397413208506408104599646197283731736476618315997162500838653818355741434300085817551394934253138925845770740273751597802202190864408725814164301477767840523552902400704217320213149117040119214992303842224343083478526936414346383296542225032352749138504419702253516205869768467227939237407969472470528885285018057362457210307605904689956455226441797698565774482531638200298388999003658969790834721007588943927063876280579265603842478898713811186774045104673580372244383694205234076615817407141362455431736270944419357454680917475543452167683884936836540143571253909810323231982885657312022149315207313225133073153212012768737768681648987412116115743345584213383875450794269377229840891300240709710530537960425733731406498337541347218452562349152991634874046483192355766932180401227638789789618145768847257209325543880995579755669402648678420458608208144254957382230324968019576242061323248051813623755143923585908957059723519836698484399940527441370481972386343604443335077143523608252343598933144808853438225883450914102096579463630041907165335336474429145630989110561622643478124529536520620071826524562917747245318157307754979588569431087750762325997096466831309634757038175372325726454863406721039365718307048112050070285006085231503520461059039058190737713036771189859961281898569903576048968139869437164100578384956652728416150227940670388664813523975338768126211246302338207673332703901680508407500120625666836870503236307971360633658493430282293738147669279401277943463451599960885415177429731278482632613004573454183455674108213260149424111939129021603581006723428744904998276651761420594028720638695797721020994610258423592794802853077011332774199350783390000324692838517149515545263986627621670472033517462928978783915541736561015703828820793945418785845208881700506441884915439611418665810073337437255628278748891958939209401462394930183830247329457910431460749248880418848816703849784406907153657521915154340035614274380867089546326960222130564391966395863547110730602320848694141093425216619484476633398202189334412950003378348568177970254471614763209492508787918884878718265623271021603050171012312075061265447750725496670981135497233015103645160086985702783766109726052558299852257005738987162738405878495709052876945898706119293283375647894372793130512123890886826597853981748951286692750261579077274769953559911858612739966565568161025142874767405601654229370641886590176335257956395927287081818952896032922154627337125974205543742754179131223935009811720358609833938555423512447350938732275623901903293800657655346012746922821649187216230501441171800347142042306808616541961389977539767401666804161733610811288078078248263626909280664522641551116668958764223178040311588610999788493954613981)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422945697694129774938921176394726706513377856686508216255097061888,1911609144309572045044108018177,1383067065025587929107161293491814241485315,11330128952835665101802556698125895544821596677,1911605516941763334408210268679,89160208999415068875278968714780476492451424715272,1383072382911126729743571473416553676325394,51629113488056970171851436398478131898449339705428691681427988,20447135084343908156484489159000598,7700155583381474121775351945533075682777320317210180403736,422945697694222579929612614788824843128086884107753667477225849378,307104350853677382245073444,696982703330749425451641064552421783814731,947457775045390215982401146882344164278860,3783299521305122776650426040912,93912721129903802547954419115195395325649717871258,50624531963219174787302890094086010885015808824679404188615385,84415146381855834886761147115072176933,1383075036985998961177397539045711042495299,23041778061239888141703923253003137,304685907909820435555664874,93912810349249392495683598791308063652465402954736,3109852876342722333381017650162,664272391165903886100738620193052010529781,304676020473101509591974903,422945697694165704495663941157600078231828036615618408149755347964,93912810349255374021664630912736130784236664505341,380830377250558023043826687]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2800173952056560483675587505062908829241239718017544776798685557215580898162695499005552944611269164724874861953249440942897410674417383349680314614055947534930836375800406014364393040832537240791153307910746622648128167487885375623719806165478981256728631719321861295839275976057869559618284110453936016498905395668617153940367620403862430655263532894091788014831214838410490901111269678651765845482469954677336561192468208285345048345561522390972450781004893741179906920187609149661577118077460592138167238145863877426910987512611422862850019902168817728254084750199395884861537929989201715567138979413384970563885885230595790268037096088914717963386570531466870042632039722522980722517177563676373737643780360628099989771437464598216399352394681549949353235736294793612243229397978944496709946944557963581530612976742897016729144844028777033877392259953501246171700258578824686404204898824105523603462739606504126784294945155200183284604721689189949559426099920707873807267103700137243308539773989489024227768778715884540346072289057509677399565293430094694153053283333467993053082412950300798915777666762411251449670738890169927561065499882508263416392582771340402348122272982054168278710836956437685580499988087239189672479032947127004078531283835987236010949491758716869141472191383601804651182824286876234483432108235788921694804214575480197660824691338772083232701377220075709726870063767599422648479663294473831075473382990042223869167268098540921864011515230857757568912540876629294160084953868872550877700818342549624504554205815314343496326475400258693963330996171892184385504081452775850719485002141013491974746860205463850744937737672322658754754719682755794577538353373626455485290636393791358712169934302994070540085958273772278037149091932602568949743484791716524122217824038772200246451402100628097807049255394775980249057257008456063922079684517352135260650298664910039411886018334058932847223525934540546700928266754276070971575864732900670726061270797824214537693967304917213251058960102645049594675603257152082933494245690336595372438698726448635771338503970684503134894121676530055254249856522550061622188389252536438893176501785058822876191130949391548636553876232799542598132084758915547742739301290896680666863422049050224443026412549830934440604939023835876870456266368889083934509431724461704634020608278992289053770928605989386212694538561324910739006604186410405581757145314649691412945908403120960915499857185003265490157831696393622453290446030450198030793267327800910912001254775720864040521327899299849781506453416506783747792042201946883008823588372759379455298103651655222986407454628131486729379478890623820866894351782671604696559698018671753318414344553495679468724185074238172371944714974790383737754387430928052912789222357057594806049909796032626478668388911651006109483469896595685494105246828234755146750569974590532809850408644512907442227346465080640910)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11463966107082294280437829661925809919037785273,28041933645486076708027,301056326834233094724371645,2069084293080146187348253549287180439798974,232516856266270905939886767085005489363255533727891597190272947987559342654655,92084772988638123218610740003580348411574968304981,769333742381051023324640041310485358413254943401493863,2387025268239938747703778657684,51629113488043816166493614734128421018555195628495854932248053,8578357880736395513882114772437383168914758912525476716734760249843076687162806270165163263313407]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 29113198093123786448267830674223328996006149851105596592503653487351090213630471932142616897480644665418097112839667585305148992402328399706901394890021625484474543460179171640020508914549731458359291687500166534597508550058991484058426693972680163754192396851017826522894513580870880699553224272968475371217102042479027339380725217649851534391433414896598083446450794308811411603921575154909598191545534320517265481800232402820326374218172263554398691793244404077960594000608639885350871643295158625008985267108296384406689308524380922432675996767346028116786769154196834187490125835071666958274391325037841714215493632320525843730530019243998184805454767614095268752176916992274095873094354704343841667760154601318048478367302221450333394481722560606400300067610367709177377574036053700896734921152547534270831105264312976183663012160998712495297169672391763684045139390988097811724547806979545902016012676189605405737658691941589647672281973300723652452478069971649209145082522563036609728976857715145690644748657660091546987737661041919167397561011254059586346720968159769565097618837723937100018314988103693616766701123739669737526820944076000544719442914804469385647422770835870587182710565655299376671437307002358582683501522182267149751249762099511363151934308153306368714821483746677217206208035004624123625631775549669924605951291930633382559839368240437981476718650099842937599342599663819116196397876331696862688749705336593577987920638435816199109414191451783844235763659431930994284587655775602946984951397343624430656659484252178314521026550089504719159745397252323234180395381778338190001268555247470351428992207218712714994325188006794522223950560766035045694861302358901802388150860259597557121888733304172729916521651156990238483608901980524320874434574362106745653702297836223745578760314837435248674796479540555154584804566218612253459979379147833876031552250373328636252058411450190776154060566196096760243164224344514385221548936520960606721521772689680831668150862704208163713996038418933777888639286886671848471424989782163318237465997643010543265603613011547549440375185863766223846790787684762082508006610828992489600926287022129981228228344694668066985524100193851611942145138200651506584500337133935731829532830736101263811212580075329772814275433456788063727968978161533811778588855669041039929043712409326832116257126555900078558227244164398487223895234572074914650079592133604375102571452793617646671117616299079317302848072095146299951758777115982006117633835497228221797299260198265170447154067057407590366269878963635545954463385140081323230962741900672953860702946515016832670436707916128219752268295424136539948484686060958018204518800230783904527501830959141845243943435067900876158784336681669403006371396485888672941724921641111079169289458772666278348541)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93912810349218154745346712680197207115119931606607,5567651932464301172543697579075713560597872055940555891667917896140370,229723357364614671102101077,51629113488064279776564039891213970108409043470184773859395158,25074475168374848721840588547683660788613922531080725669348933690640263781343367546481,373638796335083972243079372460896682569592036769907764156520046016737013679739,252573766245130196342268898210607285886,180783526831121752049679355474384143999,37488324114027913463425,10142403264401188948662890536420996,102809362422682293501622086488436658321400384327651222072693183218363837496452380677147354827868817045,189996297818210020586630837362620656377682108280104710377158254751885305988391368521434775,1383072378530007405852909122619987419645596,78432890234032042227297744158949951133,10385851610442729025953329240065695,109623685276234806269720143560392077885868180915873,170825919708464541815421418639158658727,769333742380991133628467614251016262009243667718194865,3464771155510556315588007830153975660087700207079182645568065603618488,1904778086533641781910870622138424976017915520291971504298644439254640045994100485,51629113488063914623966152519597933485907710393133116843018102,575683852361658837752585733745249220748246111666094024952124084528288714411795012251338490668691767412606,1399397960182187694803628373738980460611457,3464771155510850659494483607941468029643104859842672989054991981070217,28383405305946495540715867484280453856720601505192534181712895647322818443,1425324181617152443928111325532628995656451493074615676386260091137057644282053289563901274311739001449382528705299184935323232028671]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16082259734910332974678022142664819070912424705341501794716611390915215554249816099919176001009369751141700228834700286131714527627086278860090427910785004346341719057062320984000058583439285688634617504223882261544045341810998919489375104169678671674544960048951263035950045090914225251255669376552056027581431539532990793127535061304393980002394613688400572725577863277514223875884745833422023398261224040732728670833312380331999985534770439372368222027723205206682430570434600544354279474992327314773693156317428847771029657380205942623095964625568056566904409523776149602469307498945639254862730599102134536842029716443079522501500303340883840394500075159401756359774680214591627996370546805696967804633903713938301884861507767819002647119330065798730668364694752032341263281056216244009009733420942792476238249951706853683484205569362375005242437317389156924051674028118111841586468272784981424543549344906901928896293991744751418070436817706913342859334939437500880619440429690411633892383551638189092808605995522926029342027164374928350681373926574327095674006679298998897318541214966633297961591071545129178210043246223845720692089407517966074812514910827544417106393753420700171293843306285694227593414062855558837112390268388755293161474506301948920624310335608004214389109930889899640614463194365242368967511006778469957006587801936790775070523575423397990178364626350039779664701011479863009480093928320158242580054006924251746118945717749452693130961565806622590243726345334661146183933003890798676237720641220205667380438154089891888844473525000537347321344519748552647008040327788975262278118592591449808389900361903130678276297269859325954919335931912657716803886227806816789177907861608364850768697264433422192826881937587753804393029301611663194070021643876895587004204027584062402689534350548526493148267519989719612566910329914048348718703201211009363073864309635203594016560267171096424415865569073537399791464134755876158416732977135290125544514042229526648798291431198953592889476800791930112443187362743345711392974764907714105015441273276715318131782952433434327492285475202468009825546946943693770568998195483397584394265735098279190617403967458048144804831434625024405029619799931952437173829482440317025159474197045473277453220617847516143692490965525810498987453141335035256014869160950828332285682826838590243881894493646348865412709412895500801502099952344570777083636397428946126131015861315343624213005873740985742985851197029853205438773729862824580462707491008323407045418947617811701475509095766044719641506670288345418656743050000822728987649715146178005625415466834462124305572002409332128239432296121340862689746827249817060875412343388988380964399176730969893978331305855243862988555978079432355538661827782743435452154082222484861482776483689183657640729108545757967075641806682247658131759804422441595410361726019376505824072071635283915871124719208)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93912810349218155151004822780654734011814246795443,1306799941954410540011621403673898104703201,15603942084877519145232897987542218835766344550916698074195340457341839861133856688391,6302382017585971592512272123711698186160742593376978454808,5567651932464301172543697579075713560597872055940554684701017662966153,769333742381100055223226993335335195213262462958094838,6302382017585569983075451218474917178007082947454828988920,20609384455233922687934892152179196,10705599161021880120307719705368307136902515199]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3393069436088109061778150291074765156667200488690884459064904663765919164930196837940131871991697354417927292436337628149283430461471909131489980225358120625739943352187458280990621051935954317692436718167664445234306383549184016281033249973874974520564765620846331403136615120553445871483868038001988786639514336563998943570795026853817300540460950137160575406990651552806460308677347811361683091025142947510673210720403667143057787218118692040002180575973219075402029938384684289623582181751760555875137294414809319189955574723264467895520111265627371364276258464080992172376037653253899914626615582516784718219692255225378933832261435655278271915396862956312106716494919088512780663519303401241013595060428960642021322218488595651669016117981611112314408786681403679008547228708637524828940379826563193150225409289959420023384240754515334538910804089260065401699315101238309174045965002752915571011684505595321142818733522515046268620610601541403713298132276470794455255913865182410215154106879096053414023514688509342621121157007049475725826949233038014867469651857685806720812413516057093514787294924850778917850027517742066162552273232064877108311839487154585203582272454691083466729725468560101853409042131370853710341066640008826676557742457980805922252072078083792366431287611262183332301277391343230273794697844758766383932926272213192642337496482732821850554700569173293706085399574297837525605027017995428025623135078798929257200595614558375682196093224331185466848391431241306591876996553046994662752180040755553285276032352172565164956394041712817509145679784564942553039185416106848479935439382071836196118882821958461081790144235343325159794481768507595425864470771673357673731934222028614378902073655214980308048490462014567641595879272371038984860591237294190622759435103633942783462630294898893880764410265470521749152538436481813720940771010682826444821804896140602573286695739497235867491356101103671953579303564992446204921458132519852537387458221439175341329762549211355125920093474434921511177264384157660172850737268625219360153898063107945775253051525691309692568377149744350812033677477205312855521879069263626211346215394145826969629109936775304293847718653345369418850490366391161054767829897771111393589961368238285988363794244894257912237565754209957267300796202161230298985252350881314290122811510361503481476379497434725269736058989528599949912655381101484951844296674348364158021732377201745318534112651636466525303742071739321660764675985656050666079118625821162959590776925865348249568426490450764264126834638291792403368679811742763115514061206241904883677484635931172222722591311585302578972862646817274491608797823758838765328935284674742561796420535119382786531039084061088470567497075200712000159319746604698309923545774060133020309688822662968271009)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1372183345871839990316087147386493027502742,93912810349249392495683598791308063652464865758003,769333742381094579467605921439853299461079355606092740,3464771155511046857834734212424707951299187084775506591559799256370147,4716002118546542259676456964295152604917380168616063158507137998495431990970471860126294910793398074580847615]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 16234747495682082006561866411710082064138453420465933794988683055489621939643759883779069461582254539567295437067869030468461398300282731254780432181174019268396692988442886829308798336415786110778261056304088269303430877795704071319855792592408020315969220194986434759523471938504378484407379546591515493630216886939280240833186542199784322305844866162551252534820934847553787513469862226972650321477522812307400972018094789891451276001014214503548916744878826179673272857635009467777841971183186002461828310679412852554339583921622216106914120941831385403551123409780417906143722878616702479436447936650736254135992267419016179939016339945527093795953978400211151391942097618488867477269239372151111833378928499519454395065373338995173590854593296279007366818248675261461019895234445572637542772960430668950038225278783689471535858614311835548848231191578504848514783175157551613435640835260660198436015802362453387332256711728648629959281987217962253218642223198318450717365852529818250262016115099232430340267313748665559331254413075973626659518679497178472021075025148860059591879479007637025390991622033215423833800930446131936678435675540295952482781875678287843374075828204459842172077638853741817854136508153249716755679438052431355621577640366556499080756475852617992990113246383513238713516921282609484735608357136761987639531696324308904743513747161364541932396610373873465845856682517492131971746065074753782648821349702083146730052360175470179718359099398986399655433674201630952362725223124813666490551699322084466698818853346945486214958981997182662778175583996489792951108397566116568640462124769934313097377110700219674305005658953744080744093681168908227296775501885259631677362309793801873934225825308842371472883452752392090896435625736045529676457063816274494763373148442365851324073832516340241497545815533714475986180567238948627966845763689829788736823611456785022268112192307419057909159058407872389401750121230963451725499102458078292127320132112454335327055553302195331451131771409368476664125232515909342977891945778026338691975655257953797431747662817324577120328748379829184400718172583778473706759559568455553166971569299352523956295800004240328112647176525689149391965583685909751248662637446193597083101834203477533783568040279334052636803232336479955551891017195709626206226657522090313320568568195382263317512169327262857434879598699972273296819320347664939572845212904801279221671128660252644428285732887506434454167832448918329856608450075611412830598659154443285693593785695386703783382452312512687375137053839538027258237666683112255975736400950295492081361822783207886057867916226147583570991484943192560567281995137329794858781936568353266319966047487955402700726090926651667469215417204183247436496946423509188900374849285520151974390493807412766182909)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11463966107082294280437829661925809918500588731,93912810349256703249709934642352950423713333628192,274495966981184685871136544758338833697,30830530399284500837738257286876451,252570520386038167478778741798829215012,18580598795206545850349860677406010,274495966981121821580888586054073077117,6302382017584900960719495299750972635217026434860561354110,6302382017584900960719495299750960545516054235871651974621,6302382017585079366685071309942233392794606962402716437986,6302382017584900960719495299750960545516054183095093841407]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 32069063305417307906947594392503703460598800425708590590268163082425394573697469038234548483855193121173468250965055329125973994694910912451925300777139726978033225585895563032173845318398527517113156369016718441537318052324438105030677785791964055853314205835905169554551968747377867117795330355202379569116580954169075139253826070586001919402083113601329180487281367107410584547746801372480879943600474272999330911192525627266555031572455249395749094158856783162423816358455495809555718471350523761403585483339892144994503068805282832378652283892707324541361440840910592361907803986364892337415900512585535432103138674929467668433262622851354789985388234206788379902006606851279990410899183908761065021639635079378285979947207722126339600172203475206277367778296370710227353881704437744665841627490366866946095144139520041208098326996968682178319817650756265987616469255228424856176185347093439287896205426225669967973250265795653353362769797308609637273927081063235159431107008126929832956442794745009370265452440767229069022206193380680202441348286915832865779990077071818935440667141623080956107713897534388535581022200730821727399551971320647512962763864866734515900718876245335971838535506286384342669876424948230066650372998392371397575252204480125829156583094988995442105181508335480902938166159835603455068067010679039885750233056647344446031830222119675767513031267119831055721393330237583609759655978651877657827787608235387741521730782718920809874167663759241350672884587754716384126210020382219464161249762205979806470304081530322481548435689799802017350681084529536242557188575432722772861060842626974987260386643037421121861386315904066855144683536520654130318111572771299619094523096791031263327537375939143500472372212380030596173883640435841532910648255013772656472636877340378774315293425190115098763888321328650145991041455808409945324018432533697580795070808941859796038768183398394078523744674713529689131566996205092830699709365493873766917351402527842680498773278398348923019190419961076340222886971862105199005534037348568037740990716238849913667966877586772595073013447569926126375973341846530958606008991488248517389816726961867837092442184108941418036030914131371274195179430703926410686178486283923683044018081085314574101931159408256976066761844333136028562923471218554175200087495693198534180933623658518769881942171979657580598864259805494373849114207227887829483163841957518615601804661477538434747126251749391501571663089232032047913151008846902061988448431041568959757862793898594632091264413636231025058949764029178065986342166125153097275053037346323376042275110285297772089178540154787983125209253033990850959097173834881650917243702343843922807271529252013551094903914348901599649804306007661331418265878233786772266110626138092784093197109373)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399409925180944126030008503653052968587003]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 252 s31 19968 (Replay.Compact.unpack 252 19968 8236451101298467929321659841260040140368823172559571604732563991088916536648273586638412621760080978662795336390831263149694524734347266472558478887574756952661340571965142352478962577523239822133601947878453578671912880504884639268358490298321277343124518098773669120048404092257987122011399715316375520154327787180891663607018722570616231502215931842575387078247233148078940686731235525757455852189738534048401655651078320649972284142857735342280183504585798637458882913615898911512345638986139541347860440302595219996538371783555854830908160097200324740943878853584435945668735947975923744345478193166571643650924189706714873165641050195837791337047574842835488502463903689319350639116902277602435840870276592658942290291988133545442186908472919241289793009244201354731487385868152666150110495944698801523268422558818346377612569398841796125842666609177760955488134974521815560884285688864856449382757062733646470629388301746113226866427894669458870719683864248771015941376111934226859700735174435484716379802655084007517521924148005481094347866956951054747096020926747623544701746325001519347889491377821792118461363340301221154513306779694117714054909118195585882396912019837915362327493526452529046481348652542432026981529014624028745710942313419343288268655361583705539774212788200445040302731086978064727368842555646970873340002103055375246)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 267769206361293701929571301277442856424048849038410078034710627530404825923584 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20219
  rw [show get s32 20219 = 267769206361293701929571301277442856424048849038410078034710627530404825923584 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have bit8 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (267769206361293701929571301277442856424048849038410078034710627530404825923584 : Nat).testBit i → i=55 ∨ i=153 ∨ i=156 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=254 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (267769206361293701929571301277442856424048849038410078034710627530404825923584 : Nat) < 2^k := lt_of_lt_of_le (show (267769206361293701929571301277442856424048849038410078034710627530404825923584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (267769206361293701929571301277442856424048849038410078034710627530404825923584 : Nat).testBit i.val → i.val=55 ∨ i.val=153 ∨ i.val=156 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=254 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
