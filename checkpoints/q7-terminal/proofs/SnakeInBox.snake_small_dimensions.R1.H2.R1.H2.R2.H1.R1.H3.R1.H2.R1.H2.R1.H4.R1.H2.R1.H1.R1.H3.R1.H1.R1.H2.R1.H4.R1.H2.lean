import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (leaf 42333143965709))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 25840603766799)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 98416425328771) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465171) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 47830836387863) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 88520954929289))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 17044376608787)))) (.fork (.fork (leaf 50029859676187) (.fork (leaf 120407194820755) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (leaf 52229017165847) (.fork (leaf 52231030448159) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357582479))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (.fork (leaf 94019318472835) (leaf 98417767637123))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 29140078338083))))) (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 99517413531813) (leaf 95119098552453))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 1384489))) (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128104984289447)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634))) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (leaf 59926403964941) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221927) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133602810945699))) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 1482805) (.fork (leaf 31339638579221) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 1499191) (.fork (leaf 100617327796375) (leaf 135802505322663))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 66524279021593) (.fork (leaf 94298575369917379513745432) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719529))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993))) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 69823216607263)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 114912724082829) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (leaf 133605361344659) (.fork (leaf 1744981) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (leaf 121510733373595) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 57731139018789) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66527500509225)))) (.fork (.fork (leaf 128108608659625) (.fork (leaf 136904835915945) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 61030076604459))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 1957999))) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762097385646) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 70926621024313)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (leaf 9445854496202495295672) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068443) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3375377))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3490067) (leaf 3277077))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408153) (.fork (leaf 3490073) (leaf 3522841))) (.fork (leaf 3391773) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3326245))) (.fork (.fork (leaf 3326247) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3506479) (leaf 3522863))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (leaf 3522869) (.fork (leaf 3326265) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3342661))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3359067) (leaf 3375457))))) (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (.fork (leaf 3539303) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 9663807495))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10470088732) (.fork (leaf 10603446279) (leaf 12080021511))) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 10470121500)))) (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 83572547584016))) (.fork (.fork (leaf 85771570872336) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 102264245534736))))) (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 85772107743256) (leaf 95667712540696))) (.fork (leaf 102264782405656) (.fork (leaf 123155503644696) (leaf 95667980976156)))) (.fork (.fork (leaf 98966515908636) (.fork (leaf 102265050841116) (leaf 116558702215196))) (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 102265185058846))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 136350046027806) (leaf 102266124582956))) (.fork (leaf 125355869110316) (.fork (leaf 138550008840236) (leaf 98967723868206)))) (.fork (.fork (leaf 102266258800686) (.fork (leaf 123156980039726) (leaf 102266661453876))) (.fork (.fork (leaf 12080242740) (leaf 116560312827956)) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 27 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81369497767951,151742536912912,327691245096977,362875617185810,327692318838804,362876690927637,362878838411286,433247582588951,433251877556248,59379265671194,332092513292315,340888606314524,464033908625437,393665701318686,94567933251615,94568470122528,376077273894945,393671070552098,19596021795,23354118180,27649085477,57720213543,62015180840,53959954473,62015639594,62013018155,230917039886381,160547220000814,230919187501103,178140479787056,230921334984753,230917037920306,459649822396467,512426380529716,442056560644149,512428528144438,512430675628087,477242006474808,512426378563641,398961164933269543421546555,58794086460,63089053757,55033827390,63089512511,63086891072,34536232497912903700546,204530908565571,178141553659972,169343313154117,239718501879878,204529832726599,459650896138312,459650894303305,521223547293770,521227842523211,486039173369932,521223545458765,29798928463,208931102888016,490440443531345,477245765029970,472846644777043,543216462696532,490441517404245,486042931925078,244119770468439,244119233466456,525629111111769,512434432610394,525628572143707,244120305373276,525630184984669,552018464051294,521231599505503,525629646016608,516831405510753,552017925083234,31947657315,33021399140,31409672293,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26576785518,22281818223,66311590000,67385331825,65774129266,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67383169145,60941766778,60940718203,56645750908,302267762492004626020765821,274910391472254,266113224183935,266113223659648,266113222611073,274909317206146,274909316681859,274909315633284,257312835670149,257312834621574,257308539654279,556419732115592,547622564827273,547622564302986,547622563254411,556418657849484,556418657325197,556418656276622,538822176313487,538822175264912,538817880297617,279308438048914,266113761120403,266113760596116,279307900653717,279307900129430,547623101763735,547623101239448,547623100190873,560817239724188,543220758712477,543216463745182,279309511921823,274910928015520,274910927491233,279308974526626,279308974002339,556420268658852,556420268134565,560818315169958,560818314645671,3723878398533908715133967536297,2416744296976998188237481873579,295012731564574974149791917,27451673835331179581616,3367337155829698736959615799476,311907879299243541086212279,23909610725211147210936,10469216441,36780085435,38390698173,40538181823,44833149121,3490025667,7248122053,37853958343,38390829257,41612054731,45907022029,116561923903694,116561923379407,402469848453328,398071264547025,398071264022738,402469311058131,402469310533844,391704363136410020340699349,391706724319651455163306198,394124871286943072905269464,33945864629959086248153,191337842970842,200133935993051,186939257491676,472847183614173,481643276636382,468448598135007,472846644646112,481642737668321,235322603573474,508035851194595,516831944216804,503637265715429,101210296551,37635807919851809476841,257527913381994995692802283,111947714796,110876397805,102819729646,114094936303,4209126706414113260082641113328,473913975381508598435877105,494455678061052546466844915,22068380863841420033864592079065332,295012731600610359648588022,2139382855178826834701491671287,113021456632,116241895673,1911609144309427916660282003707,102822875388,1911609144309409902263651832062,24989077512599129068293972283920639,2416744296976998214624686018817,36750364204313750999301,461828554846805749273661703,295010370147117758516138249,85080409585223917500413821525277937930,278084965896596592349352204,31288614639056880046350,3268312835528038054057002471696,102823137554,102286266644,113023684885,297423793991242605182685463,28042366043830084112665,229723062631056051436032282,2535609505025548435034754519326,478750269027835068952154399,484784271504135513069195553,102285480227,3819501137640591653,3773396000105323967912179667238,37783490022612003590441,2535602251470738818255721337131,295004909280271238586569005,308304126367774272855937327,2525627403204806843238224007472,113022505265,102285087026,27747218134252147839284,2535609513438380717716632736053,37783417958417406103863,470287788290532664729211195,470277161668759962972721470,67797605706495997883648211980384342338,309522645683378482929439044,2139382857244862184151906390341,1881890119114936044387171766598,309521760131563359674536263,2535534551181848309879687385416,233350725533615477018628426,27009186215327559356747,105505788236,461828407236833154376339791,3763492480381354750471275680082,10304702164991478401066422056653139,111948763476,301056475002715806500065622,37783526058004213338456,3773395998924588214412358717787,2535534550886862543083012657500,111950074205,4129922732009881355041239863646,102284038495,2535602259293131203978389131616,284130628156466261864092001,2535534550886862543085429068131,114095001956,3723878399419406515654096589157,101211345254,2218609808767145331504047919464,2357267557714277038278685790574,2535609513438380695726400180591,2436495720376259463441191571824,308303240906033336071000433,37634654943360616010099,1822452069906183584195434549620,3763492480381408740881655828853,302266581756288516842918262,2535609513438380717717438042487,101212262776,3654553756333927461526159757689,29856974740725743986936139547644282,696982703330798953933988280747377105998207,251485055297462513474933122,301058836456188620449812868,24989077542822864908519858592584069,70456386216624323759461067773664432521,23041728506159402222755218484400522,111946928523,372358007887384040822149517,115170382223,3367340786149004507199608328594,3050356800613450082208637424020,30992789678531565876414272769593749,30992789678531565930457468298039702,1938453072505124126963317885601132298506650,30506011840789780536677421177147804,479948568225676996370370974,301058541254246842370396577,297423793991242607867564451,479958604479581744309408165,400169500385016218778800550,70457359891139638563532955323616924073,115168022954,116242682283,3773381483992360453135567294892,23204007592447390939370031166296493,30830530399284500837764636974944687,308312981777792938081489328,30911660023188307938907181638259123,3783299521304960605267365433781,19797899912666431536179420566294967,2535607095586705494845100036536,114097164730,115168154043,2047375332365407694500056957029573159162300,4129908222390964493305439719870,4129879201086446822857483096512,227305210955793596409876929,27585315141253940271372237661835715,276871759909884336914338245,2535573237251068093547833954758,3723878398533908688737902825929,295006385145928715806052811,1911609144309554043844301951436,233350430349688099058618829,3763491271455589137245717565905,28558900489821458297999871284515282,459410555597551108461859283,3763492480676610742045980365268,13470989573612521290281505942024016437256327639,102283252184,115169989081,3773381488715303467134850044379,696981374102783336583550534367036677165532,30506011840789780536692826153062877,301050571432061101766021599,3763492480381408725488492253665,111947452898,162184964378319173067663356096038965731,3763492480381408776077034000868,36749337333016075899367,305885979580639835958940136,114094019049,241814238730091270764696042,2535602258997712979467032629739,461828554846790343225610732,249922448552422044946299815446302036464,1822468994867658184605565194737,372366714822651027402134002,2466199027616526871086307971572,2416686261748444168401519415798,116241764855,29856974740725743914863152077509112,30506011840787714231125196656087545,295005647150034184015811066,5397335743342004957008384139956039195459457531,23041728506159402222755220095013372,356648170878889568489378303]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 54020846239841138709004589578731864190955892407677568384495783711402715487264009874323963643344050016955603018882237730343714417029655689254072296927846466879537074977749518855846975549873950609326199466298619138062010451527723664336976386527298527505853075440800256321454172426515953497820426130561468941955066488771594324578518436354269717642256385885319480715129747383386300647872428277238039308025168554988686251097757813150034963555572844389196784453042719400087286506927006062428200382504301938228171545069803308270899300631816632256428517459557640457029085640663081519105009395292480018784647867572649596056891126597341702420675973323000000979197911317115465056645687924511917260770857731532701551742754905109802371169651330067805793691543146192015336599148498690018472188565179960966701411461624577780615209682344004372998107499382910777052187632430746442170486011152541818267923487443690373657774722008732280993693070997145151060903738027733307549686007991976364124022344519990387391127116173859769864266812466936069546423225530362293865865096048829884137235142971139396971189474106623354884989504024293715651896204264682369125117580461552671480703450046640349108258811218651778247111380540569815881964638780599053624081843960022011985514412469248024201895503613121652453542533905536905551206554378971515700063233394218849756112485874184212247413335575878637244125456170267864719492649568505759833617220428554231402221709316366518080400841995653827120353527632755275915728953613043785063876038433267323741153769081990863648516637778817415623806478404442922743745765585491449613476888866798321225283850380497608325327324421288741226488484066535815440336844991323210894471903470377222202355959895565141031087391689838400195683603842824427919133498110785703363268711706523051229487515369094716988655488062655392909845504442923989308687233790959799281059175437142358390605463122189811406494221913647515667357582733028676876649570107610925283336120859914064168336258506323562254267349481521538852821804665098281492720737369753504319886204625658829300106044182645359638262010333179857073840344178899005496362449574252112260146584461594349548465687481899512928563134847935863063217538348503852062742935369256905679797952283053462814362768212430642750866299881014285161449988273470534215462818276234397971877568417693436907791740204503342746307932464621572070478494467628563631443451427574571894084655146531455340511204482476661528722735220757078246254806982579678484312823448651774737618027084754422687584557316814864227784383437756252778866631439076913185034743697831335211426528393336982274795143374204379752643905210364600194527816535483275329418361423175818957218262324899354877806190452993489014745735521946320837021143920542393603927234071666317932857760854822494266704233207457248649122324627231719315739904761296555293817014233517923222018850963709750783248254794179447377299622003893379878479207831937438713418500549741535410236421397759789211824517317337949304440944238264204842489955684918001433062566414578637386413644380166845322342509511020433932668163358468889588100894549290778065181376575236102287797843453749097449956228211884277325495134472334721031642414478263764142836879602341332000850435967159409636811472014141501658065300127277312753048986998710230373064635121887729410705928405821037235628225674573002230006728705261297491460005441060944051865646656988838055811397463793994082487060287624393260457789996524277295343899504198760045809363991540558124334685856233682261085946732338347743983779634590120096998820100788181470917843183218352409548444420386797679425357654001234592334732338177357607782805143440181300285617502678792279474310678886500103026001088190909794786298693758928279528766848713390217706081235104977611551805298347942854128764836437674337733733341661522004666710187750034633021749842329256657258950397834974988414558155854340180900297316693199486453630089750509128003655672676933317167235894560690647531198574769221408095252490611716132013789485353382963785449902240411253944819543607176597287462311427038425210458203906792742930488260376920278826159858132006274069816073115167071407281596533909303640880796412193124699063809260792463468725751026655607931825788615742691794998838654055068658831205378282740432360165819766486375054898059425553908394350764737494889615152709311645129916390484459368934363771871166466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [67797605706496000835523644320311874048,34831632655246777520642,3050424501049698372594478256644,111949287941,3733767407458171298338078069254,285340734711801393967174152,680645824944624516937202231289189549871636,23204334447303388507430738125689366,3723878399124258614864468775450,454574999821002989960434204,29856974723800339718409370964759069,37192743713720954688034,3793203040733890052314860622371,116241961508,2436495720376259463439580762671,295011108088938300936131120,29856974733472189105270564448539185,85080409535713575534448343484636205618,20122527447360128641001240997892662,3773371812585659403318149386812,32321614270791040504382,2436488466673677744489534001727,34240472037204135481921,3793203037191682791817545257540,3773395996563116707419159269957,3763492480676610709047746138694,32026394321216353145416,224883226236858985690337865,165503977400526574271293477025328632397,470287197922664710911758927,459410703171527897864082001,680637185043761743939122031412482794525266,30506011840789780536690616122511955,304684728561435151883965012,270826835159379685299524182,2466254643221887598878313484887,28558900523671824005096054224491096,2515763782460643935792207303258,2515784337298990773606111056475,2377097571032919202356698878556,2515784337298918619251828658781,2377133843235266650885569974878,301058983453621070770016863,308312538371308845818253920,278084522940507657128972897,2515764992124405432543969350242,2377115705658155242336739463779,2278072040624558996555669770852,2466254643222374060205836931686,3763492480381408751883483222632,32174472690159777059433,30108185147923100734058,32174472685761461817963,34535655966782998516332,27451890065298370400878,34535655962384952005231,31583672463447323906672,29517529023204852634225,30107896891158669955698,36750039967126250623603,31436639013189729227380,285340291935918021595533941,233350725623694065024930422,295005647186089374683271799,308303240906033340366492280,279289906697023172663087737,297423793973223807016079995,3723878398533908715125376586365,3763492480381408787059264885374,3723878398533908730530352501375,35049271596843900279592537636475520,454574852247050402700890754,10385831787687244639828752843969161,493256788495342665231176330,493257378863210619048628875,4278463445251997265129083441804,4090301392622498481251604566670,115167761039,4248709354123799555275068379793,113023029906,116242485907,475112864947218479671546517,475123491568991181428036247,109799707288,109800362649,282920816586834130061038235,282920816586834126302941852,282920816586834134356005533,282920816586834128450425502,282920816586834128987296415,282920816586834136503489184,30255578934535570723490,34682797512225863111331,27451890034504525222566,27451601773342047933097,27451890003718199644844,37783417951811477476014,2416677798529620899475105157808,2060145022143449308805405610673,2436534410725430145565474788018,6253324199153043715372595002687911191823701341028619195061,2416739461273719756116578144950,308312981777792936201654968,256319725251937743998358204,85080734133505068915752721102109676223,167502525477800362327216208234809529026,155537688445777277236388497035341140676,302267467019816075650634438,3723878398533872701730917552839,2416739461273719753907621892810,27156778182317086839500,268409573888093161519682254,162184639830051325739460439622682809039,2436525944407211570107343934160,2416739461273719729718365950673,34978377824552296485586,411048357058066173695496916,277154422952952319775224271699651990232,37191878987394166723293,5709649634589860699391478786239914146945471205,279811905220486822755186768686405522151,3763492480676610673863373525736,224883226236858985690600170,10304702164988673919436088834691825,2416730997464582686614689026802,304682365432396758633714419,24989077562165678022353925388538622,299846662153940440689709824,277153449228916991009307096971806905092,37783490024808610927368,95841587978,2535534550886862565077272662796,3050424501049698372588841571088,22717170333585195676965467746669329,4040787420632753455921579234078,1125473186273193690495435806302118689965776031868654370,2069121502376488532258625379062502541660966,2307797108824817486477393728296,18662045389796671472433365094568745,1822468997229237788991648174890,85080896432399607344587011642351162171,45677323562231731524274072920384882694458347557694,2228535091960079097015898346305,37045314008291889779523,2297896001934901052658784932676,295012731672674566862410565,696981374102783328122250460749541778821966,1328615238961551985240533201467905381569359,309522645467177110828192593,144900943257859851879234402525700297555,144902403829043057225597377790586196820,27452052210267646137174,194660524026999681231360855,298634195586411921426682714,34831632655242214118236,2436495720228595419067758449501,277154422952952319775224271699652514658,1339506269842891825582891323307040767284070,18661936413591938275638080912036711,24989077512599129068293971209982824,10142403264407387126731452154549097,295009779833293012843762538,3763492480381156550297638572907,2535534551182082527850126414701,10385811996363685016678019982037871,85080734113695610434880810926968804210,85080734133492979066594167933251490680,85080734113695610434880810926969328507,285340291485461300493063036,259947093583189105867264894,309518217906306064357266304,30992789678531565876414268742538113,29856974740725743986936139279143815,3783299521304960611864435200909,123626479682905264308842688850356736911,2228552018249989541686609056657,2693894148418124077380078539668,421296977813948475713177917676194320298541012998763252553608762360,10348711022575679704993949083652350580614829051,2297896001934774965064701187068,29856964820279730287453196325000190,2466273990020326951550674834431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1428712692996701214089138180387433352865633699236466456626449878277223552905211722648618070100657789553023164443141901237002193417595994351412542120656812424170382493733995166511942610658596769290642496382962810837967013516355150413444045555639031849009202597755020921387576954470246948694573213846966818886486870431290501321399414996525689014125531519516412260944339753864230649572619037724332509833157724595606853808939190913885174278117424337974814216926158248335641235776046272016163774456355448851257743660671069328569667258385515873349739684470520186558868296961165445436037746954040071952394424309459058537574912367619695107987095917039244015709617515737163412973433493728191420953585479867407698095849974812520726764180600443575256228158736104598962873299901246546833513155721873201396689863274081252249545682876757713033377597057566775112019562549993291656365152782817098605736392757935800794252744992215093595545619172298606086777692363394575878824126299498170427971359785318486358392173350280691989778791887151305981187977803291757606139023116318501127976154174599883246383074760240076666927452326683748821038159409372146838603032599642001520388860258231306729636854691584172252964966755239526245158696834044090325471443480552638653261068317789166687074706927637707971315620294673755369004038206775295859569387263127658911001975666264668339509922349826265668938012407815891530808466402525647213032721748971886573189580283358515891972268536666980426766929475280025265522957768880636861940861972023618603765702943965003006991038405127736521955707571807348666451024888001967259729738840893168971307609672212465196426482051813822921824200048889623963979730423536548931913833694155705048078563162556937957217898836570726266331541840452362901971632257439905269167778239306353992235741618088963329238133975968180107721556030201325330271708124730777000314571403826740755045402158971535741723025878781295337038185836035079687322804025591543842890614186210012087044831317871796665783094834851013806712785760002763641331546362667489107361491394159138767371862791970816243367675699844651528759332246661206531419624745860771839014671763173669926992704047991376139104171588106591788831305567496282323944598490583443696515811305869056068278533049094930758212321452617123750341599457745883087445253239423679680522922168093314118346243869090568434837591133625022552137071655910757916879208757415364387182489116252199344630886036001738898316698572024323258615546938170409309872632901094573834742525406121207909659545002524961561760108823933793172680336691228111916777891033132174913676107174737590789478237962701630899043050006259291842178444184702489467749263063439679556054758567642373273396422261809676389554205197322765200126808807811924766283459632807322212297430962341838103535373250928637051473837459989197397180469018026643104237793072708885044635376805048108871400862150472402193254567998791461179163942706118856299742395429459746317833746870068725959177354122039592774674874948268066378453844548425123375591959037578790011434182626365696462374422354440570427397123685379135119061984562490492844520283130114787058852575522000344962775559966022898014195145463457381596153198515783802315702476765706015332168399179620703352712926114206645620782548606978339624095030355336868637240154380768915040911450308881874725392021912047991148175446857499021840688344643662882013235699682073984176286876216744812282863961872140132399925733151087512347818946536518977764831009546248158597916035866632694908230987305049389379137735844982571407258240052677199638797495542187102588906946767406663561211480057009148104419547222518791540073662726694895257935636335985)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [301058541308287839143498752,229723062631075845329589249,36602375944750834127875,2436487257009826217531498337285,309522645232919560387007497,3892234614885201898028365321227,461828407020607583086941197,3050424501049698372593137062928,4050661917871631396599383659538,3050424501049698372587767829523,18243686561005654557808087485114705637470835736,84415795567535305761764876140239885347,3423140386208715813,32617194547928806298664,85080571794990405781694210867874370605,2278081712621411723947773072430,309521759789204022328333360,261155133526676654541411378,222466703393909317098968116,20203587747834646347409919605281845,31288920883831541240887,298631686324746573507531832,67798741600669224645452894423341995068,2227012519653604516969650643044061765899325,170161387176957995793759751795067655234,224886768570367602833658950,295009779797257610433041480,301058836456188616423281738,3773352469772257303688146195531,276872497851704879334331468,32617194543530491057229,1842250647316016467262979249231,1842250647463590415434743944273,44214974365898902536844484252674918008472383722579,2416735833167915194939288622164,20528215254729396253992505972134997,3050406367162404153156858975320,1355848464654430051047785915155533694571610,671437375683057604647930438034640251926948766224063353494144980064,3050387024349290319090063021153,3050387024349290319090063152227,262368634679266714182947940,3367345621852282959114673984613,23041778062448813709110373809427558,2466258269556624620181180453996,2466275197322004324193478186093,2228552016921805903403476587633,296215310875440560202355828,295005647204103770776638581,272040779520321841877619837,3723878398533872664338930373759,34805427028982903952681496392340608,67797524626382444011397843746247808130,3367337155682124784364033807492,1328619227943772032709028435807449602921605,1328614575402279006253741032043989604045960,281709381649664939238495370,10385851600772502340019491095221391,2268149173217337386396398392464,243021246520722781740602517,4090301392622498481252409873560,2297850062753755709945628726436,2297839181240535331791886783669,1911609144309572031850236908868,3783299521305122776650427077959,411053226980487224038823242,3723878398533818590357076350299,2535534551182010439466004026727,51428197180688455884024481057690560867163651711569296818509182,20284826335851861729320266833139071,37634654943364911502720,35273525725333334070657,15416473566350498960768513977292163,1911606725867474862646596965765,27585225980556892053241351174395270,3882326258719940343936451810696,5709682301696517132684382637595283649372755342,35422018535405181605264,3050406367162404153155515979153,281713661888837758700295578,29518339688731844580763,33649959941898096776604,37783417958408547636637,1842250645987760821963344123294,295004614078322860752016799,459410555597586292834473376,272040041290279719398938017,372357417537512892522468770,272040041236183747312162211,276872497851709278186280357,2535573237251032031761439430055,20771653691199793745207932995048872,259946208121428378947196331,279289021235282238562309548,233347625940143951204357549,454574999820965605759784366,251485055405562098671162799,2456363213789078203247221773744,1238086335987229865071686882737,3050430545678742395942117086642,132938216052066400712746562924914218421,3783298311641415384663353431478,10142403270453049909069244167624119,10304702164991478743359784409109944,33832327020622881016240913838642617,33832128924828120053757393903424954,1263270388498007776488519175250531074250171,10385831800987052239343518724265404,10385831800987052239343518724789693,15091123008167146522075523541243326,11419370053230332051834717591812426643168630207,25070296340730316931745904729920960,10385831803401509677656611004126657,10142205168611741242949953351456194,85080734143368688774363780433075672515,249922448552422045979533735536020297156,696978714186309728532488657483610155029957,2227044420476902056935878351458190743508422,763345238440767760225959042253959650757019796424693191,1017711189074136231503312633237279306549221937459172812,305890702577699229794440653,23041728506159402204740819974919630,84416119897857997621231704809455359440,152215024054979787018675018395794871763,2139417916241367092773257385429,1383067065512405388183758773152834301793751,1881890118967272017599482238424,281713808976379604833342938,696982703574088819461061451322748981089755,1355827192300503030087043259396666790057436,37340497948865331533277,2515784337298990780203180824030,297424236695074984881853922,1339473700024912873737001977855053291754980,2436488466673623688094765651429,1822460533715320677875035837926,2535534550886844535283989353959,156867889997223168094324783572460574185,2337464144601003531920529036778,309521760131528175302448620,1822466577016127052733388953069,281711742868965957671130606,144236329477869022768143103281522873840,308304569071606643158717937,268410017024282097609381364,1238086333625308026694462641663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 237778941688395595895572460876117880901875615070576033571926150794899477180266192048861283858023849272592822435962565656373948208504897890934911097353673947164500692389084999676070423230413796897403098358197996349298272905889069106327070605772515776316989397685570453987506704707683709781209251478624666965939571901873681905559861634926969770542723426221392951559434061734847140285933438580850924401429749495757634073065912901444932089807029791096537698328404839452930017523189103658775970977704673163466434748889748545614740885039482961025889401870626938722577307976210365046331377852158479812686009091035841324175040260553891754825104729913276756765293711265674479042303578134916709060188821496245535078443692470122388075494723024803913820318191451072237015143518674260945127497348707257887498967697789976126721183295042973894168219258437519950986936651892899596009769572329467925631336136383963202724470286865352416244892290285938010596461622133903296942236562103201583414563166566962567699029223825012720300248157292548771038803098956074284290957206763157318104151826104477483927610926740692312670331674081583535715749651066063782118525854888805992937252592469139999941155368931599193923540372953524315256426672948555744990829155552523270336144203954501200771957057890829188604936296139310679727361096063705783557358814049345700203431779729406453244280100748702283304158182113502191518538270208641294940288553048055584492620871527705072998988540747661919503315128444849353970628311214563804047220157686251805839951006743747753250351270913488929553690377480581057818167283932833940252626905577267451044618509582367850368450331252878440297487243112942186706355694286350023455899020346508889466194890646942338359031102343465281193257865262362467384023907714032933089023734429426053387582367445396649530777410006783535179266251385866771688549473085756409584624037057913865902099269115831717841600638756275150456775481657190134783367910665333202054913663185500390468793400967907360217002047094948243589553391261329903187765176660200640010144360383044043209152406719193480725397695198543328886298051892161948577994401523383909638965172660189053521863896545541505721186220678365166209273920980683850373845706478390979034151828649916029377224820767807566684780625653661141568380045045017934706245304657607448827099964034243369089868284398323787641669048226426394431836113005398081192375641605122717272497373014491456617460114494170661015239190298007106816833091759915252116383487565047995919181346159424409247061143629223193203405835523413449706515750468514257100451042872682373338225280514141735734426950647584653220151722829058785160076107377272527963370979072401601075459750251737071435376148867143841852295519674990934362512470212215694661397710312488051546183889490726712593354962592991087114874579517613499662936667884456544338915978255116240102032199431129188266139424757765761001339355138545959737340292752629071324562740385921631343886427520264548536817004058031946750444829976543597137188925435699391376486606727618398323557812652408507131345545524897230081045752932205554026862461405459029986587715831482530608744027219652367974833053071040481738101144188161325229452282110097922474798526750380982174293890031807894385917389636278054721939331768561024260214980308455317806913577278784445294192490925450226080847807307964048596199165043841883149820000025358328943569378230632164267261454723281069403234812140678642310095826941958589777678339425275344659354768761594140889600717043253875198990979955172328032)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305050719057461843457,2505823989943959364494886540806,20771653668227251693445199798539785,3763488851832612035582506210827,696981374102545613409348063619647491839501,24502408684908899866776931010024975,3367308141019678070733075486231,170161387176995471461114108379293095453,297422760703314519340652067,2466199027616472814692344632868,165508845664166816709001282403216201254,279289021235262444668556840,3050424501049698372592063321642,10304702135967960400221123665073708,2525699947904541684425098729005,151133585647605209121986097,20040902579736923990031048924272178,165507790830266261090576268086577272375,2080055731869835063319260601358853244458553,3723878398533872686337485444673,9220049947518342364630779733300458028390246252816864777798,233349692191672781339006541,2436499347153718307328715691598,20365847024664450312924813856675419,30107896902154591835740,1012748121562419363268428543039043153303133,3892308352275585684643925595742,4040861164074389980213006898785,3922018920302993473822690973282,3892308359360144347225111991907,4050764677304114359831013496420,3931922433532717853440697570917,18243686607529851354858780431838919354449335913,31885790102850254518607882222474858,1012750780342929491594304355894836433393259,18243686607529851760905531464284864537988109934,1012750781316604006905566364672278699120241,8337332507575108457567733043764159184996512753450274199154,18243947944386998034298287286977264599871723123,8296557851038435570395226319456631559716804213,8296568741402431440926244781330535959532607095,305886717522460378378933880,3367337155829698736953710188154,227304768017763045266855547,12489430111144283021803858242648606433507743358,2476177510334664025948669974143,285334240449001960394364565,8296536068313599910259693291662879780931573399,5082256036319680437936176799672136937417600214352488044815438821136041,5709682301696517112872505862614483629014390443,32765309057824266589869,233349840089919732853708475,297429254335577019732662122,19960198792695831695346800077248363,1822460534305670535827316447084,2466271563903627561578576090989,766340220938508259406779406501453341339985579817637745,2416724952245188803124070225786,5709649632595450639765904421608069172983699323,1339473700024912873737001941824057249535868,1012746790062456944364157647642601371867006,4040782583748739252703300097920,10385792160306032874743317551552386,32210308575502828848766356556027780,305894244460641159907743621,3549170796561995654,2129479336930903436314551293832,29856974723800339790458168908748682,18243686607528634410282560888837546368563353483,1017740785106718501004684419955335625767419486230747022,299847252377682208361977743,37193104116044648716178,1851221156783989188807646457891859437590421,8296557859014696159317139563468283978646230934,1176139493211948212059995482528176116930455,31436566948994058131354,28558900509164714169720502517012380,10393312517625525744065275543653899299542865825,1012736156238391615325003055817730686064547,33102734679071863861594887078877092,90989450153756107608774891977933173059444677613477,37635645818847963879337,85080734133499023252970383310095783851,3763492480381408787072150280109,10225367022326543888896037598136199598667228506001856731073,7552694799056433719919080382786060382436147476913654536143,4561089899179425227914781843156329512728875227045127460831,17530454766464538534907929782793255778792675300,261208392522552912974756495737295378405,1034582026787847104762750624130248323438570,1393966070950968268046230174781788210927599,90986952219826776075765297718142517787141005449200,20771653682734361600893746494281721,1355813235406537376486549605346396524582908,30830530399284500387288126004828157,23041619587989897652028568477505534,252571818856393613757007678949602236415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22793826366735882223209249214781397459444594242728463567564193508089949921176759391041315335548908270146499120259575677319757449190587990155984938675225973651327713404216817439471689955803471788246465869411729986750424011786959706614622101510014379898837923251385610768558304224537699360089181112232810164018090291085256306124890409674391834198915786338769081232709025899307116836234797196095625724551755179671688814705513801496688445052121782636214755052994215917971639451052263977018351186228658125627412878457621032356738091951460069132747840040626889550941908301303698481607107186555762010969732965753168487128796809702832808834738425839200595843926670537803915283995086302229095104721093852719958389203498923858421179661935126157754296694510556288203987060515993238739724001731335399630447898789608982803203893821990533503795400108464673780443521625155300053022330076292808627264679081823301206414839759629856336915174287722752146152733274673755438005868829457236349984365885426759750756246391654061952969492161398662301803946306674794794931194303609106550967196639346667570490000349936315382324188102530588279955632778798040254603143744474713173418599542312063802846890370381761569372018445305164062421728490313309944411621557229027276152127669306111723024192603029722967047618721597955967149589850542633920522587666956068188295919984059635177227768534274572027620749503686277706834632011968679963077571228439834699997427375547911617231562379936233108294695066314554465726405232887267191739587886188530098824675058273699484465695053765894376995158072191203056290649864909384716240355086155892441988299554896110475956879100833840072568433197042264880688374480279269922960414678168635579295128079794379306101318008597628114304397607422518847658015210033304673038915771576789532493481124173160175810467725587895207101557096632213860668885571664164728373896856571086235040419200395161375912616639870359202081281970045529608391232954873011116012175204211598961951613816393692172502430769210478948111686339757956920689250797245550452616496586220923682123978619303528804571741818207698258779474712425708286283519729339882255178755223987656789963350146192801545615709409846144170361073646940629432578821261728450519268461787145973714061099066201316606715857271922296377598627190206288144576629683135560924293644209613283836295471736604502356372492539049200904183182742583458579377363426272977935111004528337959928840180461194759159562854655289834228558944874576354758172952824683973165601276258903427523441594258174743199673577812287364246158527087771735256779975209507653815935586485670894938987064409816259691553543373967677679247766355309293263358146691517214819735423445382534415486327624351189890263583601956759422060368235139120420601677860053004569123332647305217020243073806531470041914455823534313754404389865421896091803282051765329363679561343980365288117994606530721857514001241459645515333251757816072145556879483167429471620833080967236111327133218748039037050347459481008501189729718486730335365776456527490338471404105757337150071088148821648817960558170410793777949170748250973266050250984688365457755578497499091567216040275460181481244535492275952381419190093051503670836113111169971256635155324708948168551417287401684475310748490709957779452630583579933981566537132799484561585042481789507307172875168490586318)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [252571818856393613757007678943158769664,19960307762851802840660115499063298,1257898209957026416042617640967,3723878399124258614872790276108,8296536070307198445673000055500412241913714701,233350430385732287898359834,147559967434233426578848588498827286571,766340220626297826627350682519953285522908518733912110,31731696813386354169903,37340155633507915405360,305885979562621037255628849,27747164064665387046962,28485069849815329577011,224886768570308230012278836,301049538270257989645080630,259946060457416992473520183,1257898213499882300444222691384,154207811095947004944420293840526448697,1257883702847082958498436782138,3367308141019678125708656023611,1267801733813660833923711408188,152878501970524879996111185098219264061,2227012525333085255161445475050470986946622,85080896432375420562882314982115383360,85080734143377149040987331453011138625,124235935605748557732678919393568587627902145861699,67965535807303636103301982684106551959524280047685,620392582558554740958336885631952198734145529722510440487465457734,305886717522455977111164999,18256159475756885799462535100700745,27585344862694772468870785960679501,67965535807302970110100237177856511227581052426319,2268149173217337386396398950484,29856974723800339790458168640313429,29856974740725743986920746115438678,308312391463996776758843481,32321992601750800537693,301051014171944261736044639,110348280337824833009084591246181799307020939499618,36602375751213432477795,2377097571032865159161170434148,696982703330828668123036808334367241246822,2535534550886844528686919555175,309522350427358332196886633,1393966071762314178256939476039450905876587,3723878398533872721526152501357,1911609144309572031849968474222,286547594045678024027609199,10214906551384495966144734774016418629868656755,8296879122127383213823170972103586475356788852,180784176036588914836150370941794523256,295005647204103772118816899,6228750383471605716834470742114416864362804512078503417997,10884026937243897532080031589239174628882159760,164843095772086630362388716330688977041,251482546468226288100481172,222469359995307095705196695,6253291268230991699609143387180171253039828653854793996449,162184396292547005593388268486601283750,299841055262535713952667815,270826834672990930912221355,210376116743724018434480302,85080734054267234994841383487504128178,24340010752750362258767647353641140,81756933848534357692519516704634181817,2297888753102674166295080212666,16227769958958160909168288026400957,149553241461017148740405566335319087300,83085918475215905487503445102160287945,257528946796050267701942476,1633459053337307130632313672755459929151694,766338759080059005327371242467660328829625060174928090,257528356446190116398078183,229723062631056051435837695,2416730996874286876269943757056,11419032458559254445437668633692718828187621648,92816059362789657928852535112019798887212265576725,2416739461273719729719708129560,2297839181092961383599183141147,18824027328157957710540156440844572,3783299521305122776650426030405,5709682303027043301730011855023843929941481800,1328614575402279012298370130051164511476041,37634672962157171808677,299840169386474611397237162,299840169314399425172871597,93544713900517412335757074403471956605081602529711,20447115340175244891023092877498802,162184396282631393511863591823067650492,3723878398533872699523302988221,3763492480676610742041685399998,304676758108448555307276735,31731822944967077960132,2357267557714295065875093494214,11240904201946239534567874542024647284098210251,85080896313541645766305691673683794381,2971186667128732985183248456143,309513494981273472060660178,2139393737577238715814478748115,279290349526967332749220308,2287946543324916370087401495002,301050276248127125394168283,2495990595001978371718526409181,2505867516734332337680407632350,259947536305046874896701919,276872497851709278186150368,2535534550886862565077272533474,1050915582185132003697625907298633456097768,903974209010588070967430214778590519933714138139236842,76334118192201217156621068732639298297510554466898142430370288,33832327020622881016240913838119409,19960000754931576289883107172817397,85080734143383199721572292067951679990,11419337388782212601092313507826748790755105272,2228553227175809090344280398329,2228553227175538874366638168570,1990840932863155212413169179133,8921348997653052649370584502781767165874608639]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 44848133841955218426109340735764702622730186036353256036056453107480066226996879164502203245803047805244814532760795847628755311368340394709307761243884470413593013781946093564119499294092852343944053820569482135251274442275985765198452868335143506992018861710144478426815078876800312714832268569184590393370566217509854584130445483256338460954530088327447459911860868209610474093491294682644540284318689995610957163600492951392752212675976338968853156502505702957541406140848690571507171821604626569884977390425431860777834261799228079842519386107839931954063266548223549212349339209115307298392603067274134200931425354733928412263337823148280913817043643483262533182808670400224675265084537187981976990228353903108575987725466190920579806725946680465318435677767953773863182064568641911262950070878575747035776863269700348481668139727686255747786114360859740185083998404023257206038482229491511503862965085236967796468221659614720447766633132945432149111167202898091616341278228336028646434003301519141533845701713357791988084626879085876424479501447393377609034379360879336633066333425960665445649176078527794084221985783569358942143748807466437110596278681263054970184469982944697792063304694161956917133800983931037006145438092003590455374311462497427098614819746690798374479759721003220816661720137120268161107645271157019468140342605134544443095768442007958037195937502563808604425092464343290673635615035301473689428488125232593601721448255873140169191749214851339196042025587189859612547190586353581628446331271580062911084547544629529238873799444352842662000552116829678933819137142895335080641148392482213822257179583084782411968809863619576667159977691189901967399051662362761424783314123977670710013100338944016642911011720360629279476150475790466302980789927894260879098756902491361428751780322296343944978841974386935511332507451078163706729472067585547455901697379770147962525778436746080051081658685334768359186543018085830389526295426415238956995206195810912557857966986091934901688640194825603840828481327072998375586949620819883195185363405973712280629786228520939235337845078726727002739876675329703036333730195645493737345021351517683912007243107979679430756141892466713858448776624957873997013987155962923582190630552294585689748231357985449254376167870163979506475920310166521877058548967244419119533295549666261853136628234532800582666143217243396617647077655856214699163610058512647085695662476587161916482974807410994475676298528564180166143925057165328083748385744292714650144342180382656052759075863944411882697003800735943749468250012439999284382339309447964946673690586809958654533592648240607999649547244146310840018990852211768509896500248732023006878595839329850851150220272397549431596276206590225420455789655072948432008494326915792819734498503681959533645732480554334551308853696021726589108004513737454679552365582059601982253709802610878452625583267860537954649555086274270209000447917919916079820432922505052126543786962784212028087211454756011367455652884277334194535600669641686055916406590771728264152800253012300899946156544888388743395903865014378028598212487297538916720682496090633363825114190676703628580627787961995853062918919136965580683233913159341923300738267888348602926275611003131266012308311013757257620183621003207963753157793101892236596709603942917595981993404584011096721172825151455558719757045886559177176635098415979229696406575230322295916142218212476452390487155133435992178706308)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [16227839287229204654881794856655362,11419288354222411259708353501138325068085795341,51426750325299057082959821563334497606089977871056649552665109,20446511123874201713819201736186453,3451268140492667663202813928376650528577124399631684219101002862500548,33502710378242754943685,766340220626297826627350682515115663260617978376755913,123633133204689372086849006515409787594,257528208872237526721665739,170159439540719244397583502465178147532,170156843342769957117992952387809450701,459410260233473144847768276,19797493859870327288328683534031573,766340220938508259406779406496615719077695039460481750,85080409535713575534448354480558086871,224886916378535960436415196,224886916306407997654309597,19148456752552440618924865037408990,15254214289520547583441596983941856,27451890063096927394529,34535655960183508998882,162184964348604982542909757666318752483,224886916306473968351976164,224885145419042892235021029,276871464491727963330845414,224886326190820788880677607,233350135129738491349834472,286550103253231980930013929,233350135129725297210301162,224885145418976921537354475,494478110022474897440250609,479971000187099347343776498,170156843362579416041172347382939392756,271852114908823883686699887091121953527,51428197180688455884024481057690531140886082461251397435693816,2227044426805053470983677647336091870108410,156864563384920796322829431755546958588,20527660605601787423590784580328189,170156843342769957265819141740990700286,123626317146296013716327837846997179135,19148456752551407150828604844546816,2227012525333085255161445421000677046950657,3931922433533060162202924391170,18580598803671092875245057098521347,34978377824552023923462,158193547971979802002879100251775834888,163510703383652418382148109888631773962,1125538956746035802450164574633931958349593800105302803,152878501970524884423383805984040098580,3763492480381300654498920667925,15659694097567212688447393966234395,15091123008167146522075523541244700,493269184995608166389324573,473926371881774099594025758,479971000979847245467556639,493269185067674557594016544,478762075232299007497542433,475135297773455119973423906,123628346011261584748583131484214074147,3892308362164337709785631595300,123628021304512022588186175183333792551,15091162641593873603720533023464232,124235935622082776689048603828321712276506153720618,123628345892406039988923451807509158699,1851259702529736723492725482443223538998065,9244569876172464206193937147139790632958477249250792708915,1012765404690846355409923389533189189704500,2139948091609440739124503147274046899395381,1012765404690856279481976606024084352703287,123628508171475402130541597890008554297,123628021334218952768773451411726932795,4040861166288269535616014555964,7405575221652008123714027965529863297355068476704275602237,904000881415469359945200555156261105917797410336611134,696982702843813119293798148591810379389762,309522350157142350796561221,3922018921336353441905552825159,10304583307029900516083011270187849,170159439540719244397853700850634333002,46493614582774780122341624075680801530562126309394799002453473697423203148,123626479772057500942791234346354350925,421287938664849875624097529088378780518478013297258067589915646972,301049538270257990450387965,123626479821571476327295690369186044926,2535602259293131206176607083519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 554098123653437233196246317713355995893855219079572946788829145409042604943127107040960203875931158369438191423058633437035472449874438646876926843564392489804190898777728219224764372219921973147150955763821401602303453409984352229525534903934550348334012963006694466764622837683295821088873665952335147073781860881083027506492134507543939993782023489105695760574340054610690574275363105594549736675724311932900002978368344172048967247120640202632038088766300532242488052217739929086278594298491496841532148007127970874181274688706091967273872090561102475957372465536409657080209955262823449637230303746101580541816333894395491667020021476307489268491332907684140670874696978171302936301684220993669103518489071557278727499887744680889144824525078507769387070671295369136041936179674472764235848332555950072018671100209651419753364180874251840979434240179664994191608037096620161604797284507825613629319743234598202382236365694843602858926958132830975926887696401405712101087085807429641543231780531160080333158600871181411112409424174525530590816022628901593628686747881206695911861349814347557140034910214700058248467194042333338021388748691745224827528876232187300261442523867628769199418975704967419225798304915249305623955866773756765320403555913701119716461144662672034887850609860351988449119611592114179610258886232263847847432917312246055008197024986486329950584199108815622558729340265128170262050843742662576525176902323233260445783304462940112095025477524009922114226812047338976474420890031302340580095244523815939338007534076654584070304394302442282728921624883075757975676266566308064158211407049351535847014046620207247677992287157121664963488986457187766898026293132864514935448609160327282718708702834311917784105288355244629887810583175286097312927599355748647263796018150130335457155548453457963386468578843065077712506011289049833049292754432432078371436343333087493998780780125617666616423828734931049016659128931027469173220494942761657746297899896044031403819031833975244679360564373261287249253028142521310086363919976532032767524326925983421349786206704473226447054642476206704564365281228475631213577807634189149844923826147635662115707880812747808721342935696183818754896927095579331447488333372399901388813172105397683181763181799685676157095284923030753974907637876807987306824607954300077223824222150376016083234405076155908000120136901082371838594629121440777396892099775068617737467000960763730641165631433407312113001994867234266193779981805312847501353903853101798949371490903535707996201041809223574465939177087457497607943544831279556613345084506551366044308595909973858833588771914545676298484847664078927804532359003175252289268615736795220002814172534137257570490667597684809980537911734061445289974577496308209163611525299065998695773625578907396362530255670291622105976201557036316303648521997008420293832523925295302348951051909351994425025016386404432682134734469279827002616711778283044439863771351847394535718305952642590118414010218148815228388198610284726629114661121579534280022493572664372996743519632678599203469869985473348553331605061792098131825098968525011064960023221052145463836761603708115882144475519225627454550690805726694158822718181854115969418838957641876)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36749391376205698669573,31436548934596890369030,3644649025913052998198540934154,1393924860663971488711483890042586579934219,10142403264407387126731452153732108,34156647478486546852598143961930765,9980015230933755707253020428999694,84415876746694950045612314105944185873,137394892180912573541279855301993647252872681528338,8296574195227413313757965505656655421421427743,124962523509277181815852774681908485183,10304662521891426229021343541238850,309521759789248006552525892,170156843342769957118209160354295323730,128285918037106216363040850162427173972,152877447324841993793407611504829471831,18599834247685002873054733273493700534634060895,3783299521305122719464814517345,85080896194686101006411829217623579748,1257883702847082989287178280046,170161387176930189171688992230809017458,148888627185778967845918876979084827772,34535655960184314305663,33945864616761186131074,36454369578419421518987,17282455259558744496280240327040142,2109683177372727774909332004096,20771693319790522598564066607570181,1050915582185062664546692488883644997115149,8296879126780411484669234009672628204352642321,696981374102783342633197795423546388782355,20528155833606477321839016595496216,301056475002671826032467225,1238070616261937829774353145114,301056917670486403828227356,2416686262191166006373967011101,224883225083930882671549727,28558900526093807769041019041914149,301056475146855192687615276,35273525723131891064110,421298987810708667787070042847920708973976027737960153782075333938,257528651251766743118191924,163510459955120675453223487495219256629,85080896432375420562972393574148480310,2693845784153945568554172947768,280499275220463577755426105,1012763409307201367972218403052019333897532,27452052210267646139710,30586745259802043801457001245646146,276876482798848541182434627,1125538956746035802450164297335363158424412221627571539,10214901106865002063890349812761331059480403288,309522350517445710927600992,170161711725198035613889672045519510882,2139948091609440739123470255706708730879333,163510459955120675453223502888382045543,17282524589037385968112433016216940,277159128501701800859218592045026155913,3763492480381408793662777597325,2535602254422271935235007257998,2109704938332592719011907378575,26566248156187234835856,2535602256193159370711052885394,20771653638003073131394544841858456,34978377824552027757979,123633133274021268284668012434512289180,153836785600885231371071275820128882020984248638878,20771653687574787299900318596013475,8296557859014695792830063403364899261931888044,165503977410436140100875110557945306549,165507466004696217890147705317161246135,2287990063768978781201242529208,306089561784845621641935436368347257033510249755072664235426848190,2505817945019713386166703955391,2515783127044140771376495402432,299847992139194518105267649,421295170302908782110476745058719959649637320341078797554328346050,2070082395627776858961676672451,304682366459228466641182149,1328616569487384284585354351132468401577418,5136291128030861730759689980935486479613454175637924498703576676867531,1355847134209034071157218930617616778993108,10385851615278137120480061341605336,499305107032317927720132060,1012748121805887522390798507469579367882205,224886916252408807019060702,163511271291121320776638013002364034527,20771693325834560824361698862112224,8475295978069417585916881553863771547644599778,696978712644440504751394697443645699268073,304685908990675565065706986,142243623318946167553741712589737237995,1842259111272781552308532420076,2535602250437595033926731898349,89890558366548670679558674615342541302249541901811,5709682301697815305945095982120036869661138424,170161711725262114437749460175821807097,25680462072491843952123,1050915581535956216869979941424867323583996,1012784014126176251011122203415360468327933,20771099040865473281004971958410750,1393924860663971488710597437298604871425535]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 121008842177575121140430203158308933926602007401786337251264006973966527392516307548099636812537779031195047702161990150508126970289142284417279327188296617635626587347135337698157450498857845693440124553861960730378342970131580495253212821945499946209043513282549886394846623531485388056284096034809136114198593650859488320941131685052261830871425949790405250809893595012638397292321296047388913644905421746093249870176628576780366761933449105625509173819209646143466700152007066102031009211434941594478939596895960255987381454557217365400453634096074866909431605670059152152924782813818189253983911309067962588486464640758746653907981466093894116336938571918463015493278294819155277846874685155191296595403168614597492210581969566356662426673397394606288788714382160742334093767878840081265391130390013240289391462769626267063195825875525553696916896740962142376835353270275017848091658679592754828287352802194841046198933243820983441431382863134766683338585774900230513095220638398806477278666939135472924718277562053904556488173543290700487392056546576047326423926475830917055186996082328957502172574891120932699838308420318181007702334324937736470018248798121663776054804228252652637637939593726360762914937125848411426457951632380095904520800680125610504314527352649491028897392253498860102245241111571934048464740888035514834937325914618687250375398048790702787257441637027162459296487841176927849258589861571663975618499661535564475900110004545287933238233033309696368469528516459508684815657041072648305490413423847855125654453301072701356176765893673860755432186024268155099098378819764754373462586486583201118396714072436194277706539890725050040888934920466375823133667159781614881128479906330556358294439488837084456076010013732277441078121668408326254895582030243156976930327600718138379553125221884956449174815983136526491690876577691260785003845701471473832975135971648877057255522429109646507385486571734404525152837162128928664970844806734862874701461917218786597223341000443320751671399531839096832536263160531709121031641598433750198308635535118217261129001006012350274191177480000205613703211646187605938161921039030016137083082927247051332535735974382990984969635913556586211312443250001110120440362770673078016888440136566021534502990183163991290347230747802724958992347425591513905702826252322304135562194128064950648860944152816156874239005790170161386251771832285363798417283366539569909866073738916931872379257996789097873842007014416946607153668912411428913333027028249507323522811511204085902496531394807005855367417047648381371894120728691681871492673511432244277193718894135245445510493359100612745159767394618939182757694800460846953596506330833343719472833632397373692552777386256707430554026372033448258078560656798520800954446985882105214779191910476461344377705857449983551046370017495973954673406892514484281588254121892991590794251553518508569427320121308320273773280198426390926200020771285157997899385747203435310995525476366248771227678729061938367257671514057924733557445775226441613834707730401558830981622315685062925937069970382375581055508168279706119051575418716970691959239161733117282584011942274824026938071001525071072220206601812731327438686349813680722282879936678268177425351613307440210216284533933297289089452364275910073766536626738174930275913924463112156309588690339963729746500987174578778732038171917812839399425516890481665571001742456877584731013400832393364012)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20771693325834560698254312225971713,33650212134682208574984,2535607092487310100341442027019,1263254437762058349035416018315208904056525,93544713900517412335806604094301856223546555834063,6277742341158117147532231736976893341466887452194695356112,93544713900517412335757070774923898591295202729681,421296977813954463120635101144860366354774268231538197839719603922,766332180761622518813483491011717766542561881270066899,421287938713895720338772577750410389666197454481922707860364271317,51427240792717265232408572939379229415292363335835555286818518,11419032458559254435517220553273266700874096343,252694571719112476214501081,20771693325829838331740651960213210,128285755807539946911988968052458135259,1393946128717572050107070592125471846440668,20203548096275213067685916009373405,20203122241274773864050658752470750,16227809576668409469744587881651935,51428123456270911410382712834244350883289175195740105709788896,128285593379873046701133958168119254753,123628346011261577221374701716875550434,19959802654301111958844889001008867,1012801962761146048777640234875540710694628,16771837424427804387359628987754775458515558117,696982702843971594964000974377687752777447,766329258873515788686308159555414901938276338264514280,51428074524179985673474075331320860998168338757491557666725609,15659862473130214612761831664328427,123628589439800580050878925854879817453,10385792145795233564399451903827695,10259377373352659572060255159459501309584809714,93544713900517412335757070772414600824563166584563,93544713900517412335757070772414600894940769492724,93544713900517412335757070772414600899339889745653,766318296273038641854521923767620409864694487635762934,766318296273038641854521923767620409864725270740049655,766318296273038641854521923767620409864694487636025080,766318296273038641854521923767620410531282207531048698,93544713900517412335757070772414600894939695750908,766318296273038641854521923767620410459224614030384894,766318296273038641854521923767620409864685691005935359,766318296273038641854521923767620410387167018918584064,9367379064068585740928071551866458561680444086224682458881,421287938664849875623606841894008299417813482223588555176495521539,1143478889656809782828133734358698407066442971898945284,76737569292849854389682762152890028537287526552392419186810629,2238261106272449317514210789798831448499234732869057091852043223901874321399258887,421287938664849875623606841894008299388083575663089991353188884232,51426750325299057082959819567139605749690810728732161346019081,76737569292849854389682762152890028537287526462263253108858634,3451190793542450181108587248801164494141942650586827154880689962000139,6277679483068732554072243599504346403367411793262157537036,579269030927389825895632112079754598627980967587492218614471106317,10127496852338066614673811677333010705763087403384686157582,28272869427514355970317893535650502700160200392893623514364462352870973199,3486193907448908450642180611857,163510459955119466232255983079854513939,51427535046834561935787861930581107541150721159879104130785045,3451274715279307934965210888698451881211847494050609280938704308608794,28272154980699751883641546742179139543987784919541400599978090660983906159,15659882300725386521691711667052400,7872084683424773115823568571402869812812863865947032242405792412533031030616851779370857286781908882677473179,28272154980699751883641546742179139543987784919541400157220193099819425763,925119032458382409410962725375388934316615501252346670134210706265459134321614019873234600749144214511615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16729883144854666963032235865120228276568142467436260961716406076012230660972716938727315440161651762303463681820039035447486814666828767283838692212197408863033542474333287241668712217991089227142685004212845976515574408474254467777216209036075858457834039944121289102630349835382441641027016223327667406347104828352806011380627717423851939139213383800901798254016709788370503869978836838685294139363953921075078545257069843114220103777914460494726775688032715150648590125372480493698021570631302929862189747590371102211303173355901444454193329761934770878451317268400190866877312484875863965881342028685942806504802633668052584139395119206470489142006467002731644812873034677734809833857865235092766130744611013786928432465736777347041222091786806237033453020699951029569207944832979432088764347542225510394897720097951609335517130600508715451985978357651310121254984777139189903191423643776163963026168958586481067118687509529064277522237600899831443623753470383120965890904927427448202723882937247815436093747034219035475757994229121728602193453539153478053294468042219108611034933161749201026128014982231084091841673875674590143678916199808085952913249446177354786153961056055125101777943309792894932478047583314844745546126275477024383597078099910869057452515079242768516117402988061487591723863413841343014802238278387268597377692957085101044420720298781984408463358138896066180843165727338871130181306531184349387079729786958370983446040426015762662799397707883517345197153658800248064729741168085731002554469061059701692211371942912652898353836091866314809336761149050916984216408718505810554734174259715361198329938959473846968180254805461183732450930498070559933077340157812273524575539470265244135035388099947997487160157821943486898655115305551811553164548555222466858096502875512894769728614148814050025528441548656863983068205785622715248003871125331589130354081555897422714730050939791312977723227994409353428190843542764883976726814856747944897114455845774555881157505096847642831013779221980774038153658286405091516732543636435846727057655807630156931078631133918116000567507573409175043078776127682099323211047251627293242541963848451236176558395194929470445615147425861943165825261715710416059592720687586564022244179180375013663927774328937711176164204415248474701594403540027612542953525743407207599250496742113272077751361903902972111505870475096197139942691342042163435410247510047582830782925493144679089005869663067828214822080106083401163381568361668554894169611742461208865027580296945198380612818460388446841809379951533336556247446432920422784260597341375205755886140025099821670053953338496946190952359966026914161173021529939586518389413773725179375327793873240890888953404231302854784613709100049247458308289316537873683393036521197425657305735288586547714719871013183003314437563521972884109457642190066598725261606391247349506443287604249416456805703473348270378816362094909418490950549991808903677713025953041242187572958924278658885346045571085835997100010319773197100134699573716700280769118829076152182755398761462063054766864955976171048623322336875661916134)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28272154980699751883641546742179139541328923279781912934459395312183975959,696982703574019445251869830145030343925785,2085373973080911080924896252125727872032797,766318296273038641854521923767620409864736273104543874,37193103907136902570116,11240925944123697770122046893192899692713648287,28272950397865142936776379101338608184403179948414877296935297978578116803,766318296273038641854521923794218844922399482578903332,51428123456270180570344723063649914397422249526209356959228299,766318296273038641854521923797845622381243370103021989,766318296273038641854522012934364154207081679538790865,766338392143570284785672863276261573844143813518336491,766318296273038641854521923767622034169019871706128876,231611677634022250055881418871462534949052007254538509204924095343029793333759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10474392030873011773835351246346626707035585270051189449143217604335086719928276095811818458933915329199733071454998938783002697071840660355714570748401320760916533220853132158963965136273002964141588591010156688719224870509206210848945350418141480874499698355671721880774239055859634028473893808130426059007139559419669646362615878901604877660379886798878110077122397168215295626515213638505635691860670604801895494309721935393001573802757969457457569553531689047931162626983022548599847075428423450596535397550202372473660654326705070934142185395290403516142332492574572475117884610047776904152114438849958596564125904300427769890273010029077325601114019565317515858766147103171520892687662645222664841489649886631785347624576066173494453968347937457873978481434490446028899269547043838970985467473871782303033514805677735134799120878353893504066376922698958758662051197998137916403703947336039319069872807952511840027258052725891866281248750900101820194188703741015682314230796560906282263211609627077177568830865063194685858344028055841059559492507003876667368428535711045696747922981989166841548092614725029913545892885213925493189503514622898058378682419332259761374793405914701909861699551836269077281490566776654563631289651675444743897305246037864383091049942207533611738325148446964491709969395039982690361607307219265055791876111868184935094271295571421041085719155561193473268012217235541823723828073632862577496175078990600188820035089792431141875195156795229567918962746914416552580884257412514974051123700327975073061122935275466737642894871030937105669516486854487119130116122749073602802010474082943763034486727492719783079090422288936948837984466204565753245226834977192175542294679664865338421241052932957438611908080943174924822625906044140645345592725865456239741253134347056426144341884693364506802249535261324447205359664383660364667127761537669136541804264292195200331219893545429621177422768258980431198023066956256313868577677683739728505014268745208769443259162983151602769273608926707929694607356526112249774213998481644081046343427954355320999200940125282125771345134219626124722535096699643457014754028620902791230639634664387100394395481978898490632715592719645564495087878065425722023894982928448486043775548263689460194154637520790791792960563164422241415185447398736874152748013794006453894338098698065438135582635919795051181034317317695341323036715482392395984092195430420934318563092070224872076326838058962109363399705603561242064113330380647872519051596516083866976667185964137720385239890026368310782270462987397335161299941539302521921004024842969095723667842387784983848572404672940280362283935577343138254747532798233977452754727507449456691646807850329930384944199874180938323433135950461116667385177299523294566384238682244615874284489068645614333219725859992996490089475740675404541111992204)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544713900517412335757070772414600813564291621388,93544713911407777548750466767651051674405929132937,93544713900517412335757070772414600813566439105449,766318296273038641854521923767622034295241611309654965,766318296273038641854521923799054548399137332919182302,51426750334279254027420255631751047050324648015468430185243647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 169660539106473988394123006587991678873307789381922292820184764779975303205911275938503202070211982914999015335737319908038986392459561904144509311377683001700621588880062647042456889528727466268878702549698407135950100501278461079025451273933866344989067239268728260921511265852226142091294865227654009531272070342536319339216229069506295305497175223540771687287132980924115852794703706703966488023405974334678487586799574395717656373445138693966354282396009033669554452582634601662818678960499134785441247359491234608124511595939827069751350558143767673154029013721816509364002395707519066335374211437401858157164573386839896390978083725430583857310577344941909225789785049280238490689318606738697192044579057807638641114037923492580526586223497974300620233313825713707462082983411391890291080356814720318372714506847043746741823517536673039138589801501404864943703040315359903755301998197567946193647618204489203942367879801962363602625372832116543034493290342319638310900548373791149806888921583018677768177690852211969019203660189177609346242419493839609504067568474453327111782726431526217048772348970152700052817622517369373258193586805167289792429449421640254888471553439813238398154337402132831022775496619326560457810247040233356957332823187589979108151390603056957736084270036286639982345297528794238053572339335237463617095671085587184238426010196851787153437306182943124503639314864920767850817354101167986453355752948639068183432456060740364102458103561396251077930793122735157644936198589863685667728473675971148306744171189676832058020199681902928836611203294657815589754081189703126978780079019511383750658334303341753999483628932408856389356430374259101550637669778797427163896345740668207020678062108853655452296781146051384585503983317085135594447522815639243399268954877188132875322779024074323449263910556848649551667649874300163870937396089651468442320095977594572669342326261742520193551627243758616901989168088261767055270217139123986664347172016142904055756093810285033794656229434746823655141770688140474681014974853502131803234056734895982463320985454351222208245474117887176018649145894236705011003651523620266085991294041873273393233311212521149811489300159455844412659958312609054800595692817526356355320029945611228676996974082838479086242164450888264906366576690925623180896925747618421966647597551304534150208067957722961960671233850656470046271810632125818039447656283951612025324730327577789544992698657355590419622551669939890761238666237660769185907673266851792984307933043854863347821114883996259713706688775590562997311582169571628604150609781070583343500771792300077780848293637633744919991364084143966315802863622723013585054068381105415480465737556879028727425297448406540496550237702511608109209498365749045050877262815373403439526537416578264501704115698417089600001276235586997196)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1393924860663971488710598212069490564080683]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 44 s10 9216 (Replay.Compact.unpack 44 9216 17820938259342206735991001072256008023999640446326894535367877818917774826142947521567017011330909374214739085507997483208577630881788029520019763246220826277082123543261851839266855762694429730268485317128612126409877837069327961637)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847765245463092408728457689749238058147676568072224768 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9259
  rw [show get s11 9259 = 115792089237316195436627847765245463092408728457689749238058147676568072224768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436627847765245463092408728457689749238058147676568072224768 : Nat).testBit i → i=58 ∨ i=113 ∨ i=127 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847765245463092408728457689749238058147676568072224768 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847765245463092408728457689749238058147676568072224768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847765245463092408728457689749238058147676568072224768 : Nat).testBit i.val → i.val=58 ∨ i.val=113 ∨ i.val=127 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
