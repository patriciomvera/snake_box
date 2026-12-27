import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 37934023614467) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 7379454317793297612932) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552966797) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 97317584773261) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008611373187))) (.fork (leaf 98416693764227) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 46730922074131) (.fork (leaf 46731190542357) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 8043618172539944263818))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 1286173) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 86322065875085)))) (.fork (.fork (leaf 88521223348365) (.fork (leaf 103914654638229) (leaf 1302559))) (.fork (.fork (leaf 52231030431767) (leaf 86441664369572614550798358)) (.fork (leaf 105014166282395) (leaf 105014166282391))))) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 105014031999119) (leaf 7010483411371519295630))) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (leaf 53330676293657) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))) (.fork (.fork (leaf 1335331) (leaf 91820295217283)) (.fork (leaf 94019452690563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 99517145063587))) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412526037914533249156))) (.fork (leaf 1368103) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727649128457) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 101716168335525) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 8633913990596238000266))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 103915460010125)))) (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 1433647) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 131403384971431) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416572945)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849705) (leaf 132503030849681))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 133602945179827)))) (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (leaf 133602945163411) (.fork (leaf 103916265447589) (leaf 101716973625493))))) (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 9002839869819446395028) (leaf 7010591510958326464662))) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1548349) (.fork (leaf 68723839311901) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401697948)) (.fork (leaf 1564735) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 140200686117047))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 1581121))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 106115691323553))) (.fork (leaf 106115288670369) (.fork (leaf 1613893) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (leaf 5839069255) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 57729796874311))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 114912455614661))) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 59928820162635) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (.fork (leaf 62128917192777) (leaf 101553901283135817486237712)) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 119311307415701) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 119311441748167))))) (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (leaf 136903762043093))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784))) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 123709890928845))) (.fork (.fork (leaf 123709890863261) (leaf 1826911)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018337)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025179345) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606166782115) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 125909316706469) (leaf 128108474179749))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 127008828350631) (leaf 131407143297191))) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 61030211084363)) (.fork (leaf 131407546245323) (leaf 130307900137643))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 111225898279995991730552880))) (.fork (leaf 132507057856721) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578824383) (leaf 140203773386943))) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (leaf 70926620958785))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 3187075) (leaf 3227907))) (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3547567) (leaf 3424537)) (.fork (leaf 3522841) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3408169) (leaf 3424553))) (.fork (leaf 3457321) (.fork (leaf 3359023) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (leaf 3211615))))) (.fork (.fork (.fork (leaf 3244383) (.fork (leaf 3408225) (leaf 3440993))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3178857) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (leaf 3408255) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1105931) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (leaf 14227767303) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301927012) (.fork (leaf 16644104312) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12482723851))) (.fork (leaf 12483387450) (.fork (leaf 14228217940) (leaf 15033524320)))) (.fork (.fork (leaf 15301959780) (.fork (leaf 16644137080) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102264245534736) (.fork (leaf 123154966773776) (leaf 138548129792016))) (.fork (leaf 139647641436176) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 102264782405656) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (leaf 123155906297886) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 102265856147496) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 102266124582956))) (.fork (leaf 98967723868206) (.fork (leaf 102266258800686) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266661453876))))) (.fork (.fork (.fork (leaf 12080242740) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 17046683727)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.upC 7 1 [5, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)),⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [60, 54, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151736094461962,327691245096971,327692318838797,362876690927630,433247582588943,433251877556240,340888606314515,464034445496340,393666775060501,367281180872726,376077810765847,499223113076760,23356280857,57720213531,62015180828,62015639581,62013018142,195732667797536,230919187501089,195732665831459,459649822396452,477242008440869,477244156055592,512428528144425,459649820430378,512430675628075,477242006474796,512426378563629,24430153774,398961164933269543421546544,63089053745,55033827378,63089512499,63086891060,34536232497912903700534,239715280654391,239718501879864,459650896138297,521224621297722,459650894303291,486039175204924,521223547293757,521223545458750,21745864768,25503961154,29798928452,32174977212080062009413,208931102888006,477245766996039,490440443531336,477245765029961,472846644777034,208932176760907,204533591281740,486042931925069,490440978436174,552013629591631,244119770468432,512434434576465,525629111111762,543221297156179,512434432610388,508035312357461,525628572143702,244120844341335,525630184984664,521231599505497,525629647851610,552019000922203,525629646016604,516831405510749,552017925083230,33021399136,31410196577,33021464674,33020809317,33020285030,66311589991,67385331816,65773604970,65772556395,67385397356,66311000173,66310475886,66309427311,67384742000,67383169137,60941766770,60940718195,302267762492004626020765812,274910391472245,266113224183926,266113223659639,274909317206136,274909316681849,547622564827258,547622564302971,547622563254396,538822176313469,538822175264894,538817880297599,279308438048896,266113761120385,266113760596098,279307900653699,279307900129412,560817778692229,547623101763718,547623101239431,547623100190856,560817241297033,560817240772746,560817239724171,543220758712460,543216463745165,279309511921806,274910928015503,274910927491216,560818315169937,560818314645650,3723878398533908715133967536276,35421856273850892062873,295012731564574974149791899,27451673835331179581598,25962752021863695240977312612389023,23909610725211147210914,2416152740,4026765478,10469216423,36780085417,38390698155,40538181805,44833149103,37853958321,38390829235,41612054709,45907022007,402469848453304,398071264547001,398071264022714,402469311058107,402469310533820,391706724319651455163306173,31289353326164871090366,33650536567599693697215,394124871286943072905269440,33945864629959086248129,186939257491650,472847183614147,481643276636356,468448598134981,481643813507270,481642737668296,508035851194569,516831944216778,503637265715403,508035312226508,2357267556681259372349974155469,257527913381994995692802256,110876397778,461828554846805744978694356,473913975381508598435877077,2476177510334555939557612818646,494455678061052546466844888,2060145022143449308805405741273,2139382855178826834701491671258,116243075291,301056917940763964056211677,291385511383846930658562271,36750364204313750999265,461828554846805749273661667,278084965896596592349352165,31288614639056880046311,2416750342639168027681126224107,102286266604,113023684845,297423793991242605182685423,28042366043830084112625,229723062631056051436032242,102284431605,3773395991840173693419877044470,696981374102783336584288512231770890440951,478750269027835068952154361,102285480187,696981374102783342633197795423551758405885,3819501137640591615,101211738369,696981373615926277934134157719443315626243,2535609512110016986025940717830,295004909280271238586568968,308304126367774272855937289,2525627403204806843238224007434,162185370026511246986551563982979010827,2535609513438380717716632736012,37783417958417406103822,309521760131528172886528271,3783299521305122794240196153616,470287788290532664729211156,20771653705709708188292620749050136,309522645683378482124132633,27009186215327559356698,170161387157184808187556202357419348260,461828407236833154376339751,3763492480381354750471275680042,10304702164991478401066422056653099,111948763436,301056475002715806500065582,10304702166201142054406405964435763,20771653702081897369456455469699387,37783526058004213338429,111950074174,2535592586410618522293267632449,2535602259293131203978389131586,3723878399419406515654096589124,1881880445346907620353327534405,2079960525695456527984223686984,34536232493505190302028,2436495720376259463441191571789,2466273982050450724810612576590,308303240906033336071000399,37634654943360616010065,114094805330,2535609513438380711117683921235,309522645683349892941975892,309521760131528172617109846,295011697718145550341771607,696981374102783336584288512231770889916761,37192671561568915329371,37192960000856571285854,37488324078818037895523,309522645611314291016175972,37193104116044647141737,301058836456188620449812843,70456386216624323759461067773664432495,111946928497,2535602259293131199580342620530,115170382195,2436495720376259463445487063412,461828554846790351815905654,30992789678531565930457468298039672,30830530399284500837729454481379705,30830520495764186554687255288385914,25962752021863400093056740364947835,101210689916,479958604479581744309408126,70457359891139638563532955323616924033,110873776514,5709671416650001142816093063617878126127649155,3733781910583005487027845075332,696982703574227489305465605738508566008197,308312981777792938081489286,30506011848043778176258150432543111,22716853402797709424417319644860809,114097164682,2535602259293131190784249074059,195868859424670205243167116,3723877189608053071699988222349,3723878398533908723922275438991,3723878398533908688737902825874,3763492480676610742045980365203,297422908529501671078990228,2436495720376259463445486866837,25962752021863695313052498836361623,2436488466673677724694029635992,102821302681,696982703330828645146361929322973008728477,301049685988345562901713310,3763492480381408725488492253599,25962752021863695313052498299490720,213351479155282403686396023352931914152,162184964378319173067663356096038965673,113021063594,3763492480381408776077034000811,36749337333016075899310,67798417171261757632956485501488140722,257527470516024240295743923,113020539316,110873252277,2535602258997712979467032629686,2416716485041508486718147039671,3723878399419406482655862362552,3179184781248341435964895007161,2436488466673677744486849548730,3733781910583041515824864039355,116241764796,34831632655246777520574,1328621887211119427156409812913184659280322,111949287875,10385831803401509767735200621302228,297428516934256594264887766,3773395991840173693419876520407,696981374102783355927101626065837685215704,83086648750900355681845256572353122778,287123632921345234632269049637967237597,2436545287220325404174139560414,3723878399124258614864468775393,32470161148251430588899,2228553225847625515833628430821,2047375332365407684828060050160025454383592,454574999821002989960434154,3783299521304906568672933286379,26043881735241000870702729293337074,30992789678531565930450872033055219,2456363213788789816722162225653,3763492480381354750475570647542,2436495720376259463439580762615,19959772940113096557003625862894073,297423793991242611088888314,307094608108371947339878907,33649779844097590301181,36601258895891119215103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1341704767674491590183433302659126361152234741279537525679871030155555709403545489402899223321343546151016720442588989659481566859999065029463796687033537813022564361253295530166641012449777872083362719188172848713945284477712038679534128833336132880054255348183629772062681132728926745311496822501536209167816387190428159920749567342760073560485168962552769676565266023074427062401614995031984569028331312129223718276798244717346048429884600554817491217860861486120528533916815725060399847315413046012448135675614834046724591622465325358855313173306603457546247294913304433669886376221714883265478423534152506891456027729197240341810048072519598678781955470825946287343893280615402568029107323684626313334659470895292819282967619447512328731688268926851310400442948499360144029804431174104068482943369164521250230098905129725071523818912992321317211610751198322370743650020881049436681784053836149054715331170329110532265510990084313753553154879810202300906016600341511336168508940119405564636346131911532291168637992252530491724096509294639603067632175928701191281702660698060729000021682768065821676497821820241494819854299990784344259725105969057404221065556295794214961206479438878229137397587591138423392205538947323767780950994608821485953083409947744176321624404134194520212569854455315939132193665081976371725620326227459333873619466972402534068053048371112661784632661743480792455958741178892282672535656374423367863063771111941956637074194648026106179399315965013097430725863277877855574329065083994265521550623204910480572379536654019226796377314959901358793201769705209042310608448638095657939828685902388054018672881874649290927606761066190352059460428942162244742747179356051597263907130962806588189107189947121344044551975522134311315055325547013594902933882693390683848406380980875302340234772791231108078565997720898930301252627440763997120692666747481214784723916037839790226207698319295862464022910933049004163994544316357880400069236203650540190060345700850202293853057789688096606760549990968988997306882102835386721570293877046169150654977874181183513723885583774926370786269021033950220164144977118854925558873147435704351632450859126587735435193769797141356125434761185410706614155388722142233309429946142016706519953446686949890037546183977003309336249257304473196743364746821652036088454109706532971109689934983930396343176215462414183380549188310903623347067148839425579372868370608845771364998179666743706352734295612989573735853423653671629898989644146351748159845053087039483349427060875322673473045794815516258530892046618740189369887713633353218949894695303174226759992391495907583486168690097522280888631679062246033030475739516917582731434682308815646920396329270378992640247949574458989181390173952835013057193301636962832165261488660409572358310397943175951955329583997241296136123430163748744416527186761981615842625298566420628443560756750773793270964314650213187192854754471257745247478359239438162660667438512964712153605948666837621756676516834365378094592632148751241970389701391403075214078398426485595021899432165135735286915731285521716254304810555383662401726285820378547634625052972721393897368179814913874246820661346680203115191989179530060816971107722736592722525255535222457508526890230234497602673964039300920707309959867008336791030685496179295793070466040566038605540934849349021814344938606222803943547148877443598920383442460284359117195017828047290727683698525053065820315349434774404846225632571974207439229449067877457720353283339433228676750222573662425636290722401578112347597264808898783029260495275291133847428009139453519786364720299289229490025743881803344083483941865428242449442764342244810660222931755745057392415956061203074472831997579804523495168297245025193472475368372328579594568394425014648666730194129694866379428456637442091085602773784841657673577665343090282598482891343199174264566677301855607176225079689608593258821018188680591499732648998709172668012687991506386593313059529160339842844906467424226298159308859849501604714735053805772113166852271805144146335606280139395136358782954388562072372562259734614858346627152810467495240907660423965916669591648808692960715133488729605475010898808188891276447957802879708824578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33059484033738884518401,23909772878986988360196,32321614270791040504326,680645826567375713745676341840716476748295,2436488466673677744489534001673,34240472037204135481867,3773395996563116707419159269900,32026394321216353145358,37486702611429177889296,470287197922664710911758866,459410703171527897864081940,25962752021863695313052498836492823,30506011840789780536690616122511896,252571493743627527547370546258772759071,270826834600862953365213728,2466254643221887598878313484833,2515783127635229241674271887908,301058983453621070770016805,278084522940507657128972838,2387030109256474011974443536935,2466258271770738349567987487272,2218641246004390527169610977834,2278072040624558996555669770795,170161387157173929478132861205995131436,170161387127454900299108231414214890029,2387030107042360282587636503088,2466254643222374060205836931634,3763492480381408751883483222580,32174472690159777059382,32174472685761461817911,34535655966782998516280,33945143970446965805625,34535655962384952005178,29517817271173190390331,31583672463447323906620,30107896891158669955645,406215605132538870822867518,442483380261475680100225599,423142632894712303955415616,423138205676134613663027777,297422908529495076428681794,1238086331854510674207962862147,279289906697023172663087685,19554540751508868847479372302324305,297423793973223807016079955,1257898213499503969488221246037,3763491271455481050856539722326,3783298311641415378067088446039,35049271596843900279592537636475480,475123491568991181428036187,282920816586834132208521820,282920816586834130061038173,282920816586834126302941790,282920816586834134356005471,282920816586834128450425440,282920816586834136503489122,2317687329479345252833615614563,2317687330660261159119456375396,34536232493510022730341,2317687329479345204455103271527,30255578934535570723432,34682797512225863111273,27451890034504525222508,27451890003718199644783,37783417951811477475953,32470161148247404024437,9817716331555491812103613364081272,295012731564541987458781817,18661797764309604744737698552287867,295012731564574964215747196,16771489008522972374407112842286819687234540157,1842265155458869506522899485313,24795342688717003559559,295012731618624756815860360,454590496815459948310565515,308303093296032159240262287,3819512132756705939,2525695107773648276458404778648,37487134910811498943129,26043881732822558899625518589285019,308312981777792936201654940,252573927969500865359264574892102455965,256319725251937743998358175,249913038346299138246847887147439755938,696981374102832883205835612903788915724966,32174472685761461916327,155536227795336892351680873532749189801,27156778182317086839467,162184964348604984166547563524107932332,2416735833905766943472515977903,2436525944407211570107343934128,3733781919438559667073521160881,295012731564508993519981234,2436488466673677744489534296757,696981374102476294813105850433238800831160,270826835087190140470203068,696981374102783355927101626065837685740221,3486308759976618446889656783550,257527913490109977001726656,16950613574683404086865992612748328347095569089,2535592586705838537851002163906,2387033735443474937917381448389,3763492480676610673863373525702,3723878398533656513547049145032,2387020430027524740010880537289,10304702164988673919436088834691787,2416730997464582686614689026764,279289906678997778231399120,1842276038448171659950460375766,36306615475246240862936,27585225980556892053241344731943641,299847992103104139846980314,19148892559436573398894741836927708,308313129279648350223536869,4040787420632753455921579234023,83086567542033778560863185592665510636,4090308651047897095822404162287,4107742508908417776,295011108088942715088802546,85080896432399607344587011642351162101,291381968834106118040457975,37045314008291889779451,5397357526731373475494443725714463767805498108,295012731672674566862410493,4169536812676645622885960160000,2337507670653596706381431476994,1328615238961551985240533201467905381569283,309522645467177110828192517,1350402617231220314772453588674158735266567,275662538654002191240336137,164178806342233996663005610312785007398,27452052210267646137129,36455018197933184127787,1285060426603059688528044073344819240178477,298634195586411921426682671,224885882604043194320360240,34831632655242214118194,25962752096817538851017280992875318,2436495720228595419067758449463,1339506269842891825582891323307040767284031,35126023839124121129794,297428959638095568348844872,696982703574217583366856150860193460917065,691536856150918650112532729344155108447072,11240887867063642683024572968627634448782267240,628608254103506612568437919512816461300472569293975172124856488813,309522645683378491520422766,25962752021863400093072132722430831,286549217611358090137768817,35420775183421598569331,2535609509748473419229479867252,1285060426603059688532028966447478678033269,11419293828651806578145828566789443346971300731,259947093583189105867264893,276876482852898333780480894,461828554846816746537980800,2357324384901914691888170341249,10348711022575679704993949083652350580614828932,2297896001934774965064701186949,34093618750726335107978,1842272409013787194297947919243,2436487257009826217531498337165,3892234614885201898028365321103,170161387157184804055089144904447497106,3773395991840137655824617051027,696981372966780223431342817348940668375958,3423140386208715672,304685908990807507532911513,309521759915285021760066459,3763488853161210035830299431837,2278081712621411723947773072286,2466267943767591076960090788768,17525824341162468728607610947965859,74445774203715787254945616538280203172,3763492480381408725489834431397,3723877189608053051911195857831,309521760167585557207356328,36602664199304428950443,33059303711606328693677,2386991415807583766335438623663,270830820106540948193809329,27008465542618879235000,696981374102832885625458337764288428250041,37634781048553328579514,5709671416650001142816093063617878130422617019,735094993445659480680706512620107651650509,409054566224848,2515764992124333313368958768081,1842250647316016467262979249107,217632328424945755207799765,3763492480381156539303864472534,308303093296051953671115735,2387032521352044518912463147992,4288379048182855850182652728281,2535609513438380717724418380762,309521760131583148199023581,1393954107331098769964994128327367089525732,2535609512847994848568916415461,262368634679266714182947814,36306507388855183971304,2436557382677474330519436202985,2535592584787124941598610723819,155537363828188415076355337539832058861,391706724553847431879594990,244588336937372382973137612716209869807,20203587757510628003137192005014513,2228552017807249618943145874418,2466258269556624620181180453876,91545703413,35049241881443712377145271124759542,2079970197102013431823213237240,275661653210286653181662202,275659882034625200912077820,2515783127635283284869800334333,2228552016921805903403476587519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 127695342261137080023216416602863737573731852291675466207013096227884470434912388141960657139678499404528169420059462545976040176085077527460422404360707135922921951696264292526178961958422091716260295301817978429419379115214594150965522976330153366941208479796677347191026040820529442970341244066847687959766786366394357673061390227381719015584687905791667261047352172429651891271870596578102923311195486700171719935129839664236642976407291592276503032162908964247692260530958995927514610325377750950910714934852867016468612314080283358578369002840237347251822878251795486126790345576117708301306866201091070018415330299864780830393894388279801416844352946989723609442400904338582793538165929800338618966122973970047723237541682120932144692474122544117323048147496659949228809307791445707931250783378096490715918074320886213381737146744445687367938734700811037703076726430828255808876316733993574233178073000621364254299752935361513536390812321960524895707634690833651772746384999958876175404890147668131580693840787206537922349619195236564462952850780668320325895342675361130731962911956819754173111132214286513945313987573349956084441027051006235830182647468202607154203769948796383251304855519569365965082974086091072753007773849159879449824540417931583972332877239887376210941953873223614141960423172649783591446350465437853799741787969144789432920045119913215554714342005737961822570777161917306469288036505803943733636039434481053247866944216885652819454507955640551561545910953538491235983935712929551415159438219196885679066761572058422099320255358099200574503662587167618602267392949529447664722703714175678375980148661163607773848071805914710916696947276118714074030765643562472840996177720508045272143222379520441439639409707500811771999593589709838167373418199448026621641582770763680963374899032908411258292147338522809393003955312019137763409074578938760426282410210048862750596445584196028497036206340718786871566701220090969469295128259702299774976358464239183490397201078536529316067579639626102949619374704998341061463052060683627730101172158095356808713370072241392803512553963297148347832368828355147258275308063709246346843226683556990984175871740248466662057641587862065652014271293952720507877532269872827302661203965882837113511060433708257490046289768411291956881766776633864100390800988817529698024212082371313688965959772570572943809371078857164402132159425558384128356906920948861521194406073928804017189607919963775002603361616142902117342454436856945989250502581459408592705539728091427974511156810099245970860383334516281162288545986299771826351299603287171825778371880622370390656746754205131859385473454973781936850206192774727469322538139346653386079884980519635311787273991499655407116032433199866111546021423105040066490809676304617500550529321337008332103436371426908021088776934739060659274655470597254671691333210059459973395069034001744211055697300066476712636552575856937587073533959753037918121302179277751609532779661707060387998708093020123376346276947880485470709726819777610736618481129912768184868019064689816109840012154222531876683301549371748830542655466678698431631236924855192145986141741595946926875465248381632803447529062072435256707576330698503993578569794470145082761847617389761287251187260999333286239435013816330889059938031354496020175059118212727140051702372358466559948800446584862054746433000022504971748786278271346156569663923667392833761174492260289686324508765437004539623973776347661915498717304515064207402471109255441874974413599864248868916037124096091029484864531938547322582720415270115133030832952558466201135782373079156722249234616292656787840314707892502318525361234659120569069096257260014402477483769749478604393431279641005682416888486052998096265052020151845714057458961367127849681488761541982180879644601774701125022139018)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257528356446190115056555018,3723878398533872664338930373648,297422908529501671079777297,3723878398533602450560311923730,281709381649664939238495252,256314707251099346485908503,30831481242412103922122629107848218,3723878398533818590357076349983,37634654943364911502369,213351479155282402505389974711704523814,3882326258719940343936451810344,33945143977044304172076,37488324131594596029488,224887211706512557116888114,3927605124642083891,281713661888837758700295221,37783417958408547636278,1842250645987760821963344122935,291384330359841057743475768,20041358196073485920746257659008057,291385954105702490733384764,309522645521233511772427325,308311652477198167364375616,291384329711228145885451331,20771653702080126121739595567404104,2436495720228649453464509322313,1312287004208619690570959212860249768137804,10304702164991478743359784409109581,1393956766192807864975043818368048710882382,10304702164991035931339861804749905,84415876746671973370733302711711667282,85080734143368688331677951454622815316,85080734143412215417198796830121137238,77102688553871819059429653044181701724,15091925293661563170064883855922272,5709671416650406791040807536877809832194741345,2060143812922481788996877980801,18986494581331917732879367197758599,37488324114002409985164,2416730997464690779602815685775,2268180609716298327384800433296,18256010919324213323190145347490961,272038565226472660842091666,10304702164991035156725125017769107,430393531643407235837727894,19797890041790804217986280237175961,290169648056909019190170779,224885882910287967639082141,307102431707838943609033890,2525695107773648283055474545830,1842265156787323341012868404391,2535609513438380704520614155432,285340734711847580704871593,309522645611292308568741034,2436525943521749829174854390955,276871169560024181851690156,25962752096817538851017276697384110,2386996251363792715008245798065,163513705120849009428325977458597369010,275666375576769522827924660,25680894486230087537850,35420883496316345816254,291385954105731089848112322,2832519253416520878227651761348,170161387176995471461114108379293095111,2535609513438380717723344639182,297422760703314519340651729,165508845664166816709001282403216200915,2436547711122496689609221280980,299847992103141523242325205,74445774203719413442108641271005517014,30830500685095895032000235791357143,3763488853161210035821708481752,4278471909355921905637561996506,20771653702076141534879512035923164,165507790830266261090576268086577272032,224886916450593578097120485,30587141479201287769025665852937446,408130129042146904501009888949836294908298787052740100622528713970,307093872184388361979368692,301049538324314381729174774,29856974723800339592247008747099384,11330003701007523999503955034236708656717403387,3723878398533872686337485444349,3783299521305122741461758973188,17039772999334722879350224727990971728993457413,307088411101245885639857414,2198841455831238706829390714120,270822702007711306288633097,1339503611224640976504080513083081382499595,2436495720228649482054496195855,3922018920302993473822690972944,3852694278103012178428340016401,3892308359360144347225111991570,4050764677304114359831013496083,31885790102850254518607882222474517,1012750780342929491594304355894836433392918,123627291226918528204865446931775034647,1012750781316604006905566364672278699119896,75530649170071722375776359697004357149160299915431333561832732,295009779797226828402890014,165508845783010271029999256279255356704,11107110622448441762810362592906628391737496865,8296568741402431440926244781330535959532606755,295012731564438624505468196,56377825827973983311141,3723877189607782855722345993510,299840317266700586930935080,218841106670827722264286506,9817805463238320359483404221977900,305886127190599199400531245,2476177510334664025948669973806,28558900526089675608296524681811248,696978715322273227601225777172449145656625,25962752096824622490822376517244211,19878583880573357099700322149078329,33059159596418252838203,2386991416988733892787251746109,1822468994720084232015351911743,1388493634910905326601866836668524074440015,19554520926333467093009867493676368,84044819442504987214297794762740173443775325869394,1822468996195931855299094811987,1312271049334613003243416990611787642377557,25962128096456822802567497016448343,84415876746691316183847136778507490650,4090442841961538353041260877147,10036348141301703808987415536960474910873621855,27156904261108635735393,365111831775401148487538019,156867484299491730610544173940651922791,25962752079892577376412467714364776,123633052065135345840067353977704846697,67965401899373310823901186760116174699382991689069,123630536551122528250182495148111205744,2337507670653596743769121789297,1012802627618532856479101710068641123079542,31436566948994058130810,1792741509553738363145053377919,165508034338052762901328217208887514498,229721734285345357396645252,309521760167576760308503941,33102734679071863861594887078876552,696981374102753636903678039636835883816329,90989450153756107608774891977933173059444677612940,1393966071681135005314471432709775740966291,15091925300919841012670878099969429,696981372966730681650517068007222308410774,90624074787994814455689503248164587532471642133916,297428959638095574791591325,11419370059213399812909366603889111180806788520,37635645818847963878825,67965401899373310823861563007157337708373469238698,2525622567353521822651808224684,27452052210247781717421,2228560480287986919146734949807,37193103907133142898097,3763492480381408787072150279609,3763492480381246578311063049659,257527913670236370182444476,51227256329458468616451328122280335883648526821150171653281214,301050571432067696150812095,17530454766464538534907929782793255778792674762,261208392522552912974756495737295377867,28272990824622714044124979732201362774135574114862612251413918509496702443,304684727642469888578885101,27389445972464279734130996704444259657581383140693317053555864157031634431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1350355524003368845998789017120207025188687011100842801235942534740023951736330372512001302775354799351381287542024754112639106734701110348675988610370329285045883428900206039321401590516641266829983901220256636729335566541303985766446135219323396854018925463665069185575099542757759406816810253374408359295323148556195517360272177355084813437226147800933733556134725186742335963950136780928057468962292733388573718181038620316280542559134538069788834476702045050478558019412421378957758791508352429126410608971390302734078680405477065994274701055914054327554641392016414939936633802607585838248123285224350694608347824632163786987485778257638082799506088279676303416972213414444282285803452882489782191590307141552940090597878296196712859663103495621390268687894512041113975346506095192400383402737116206876472411289989557938328458413393212510319350361381715553376088781733290770906790684968088128097879535264438430582503202160232410602444714453711677553906619458439949483548441233962408241024765763851468796158715454982304193727494288244359655242821474680891481101438163337458971711541282623275321264806832668920712313380574656652299732146996595036735221238913632143923227600096746949005316537907084643898772379140836440669167741245289776886101425321427331194522134082806018732478867660087802088372760697008105076829726124817549006182818483793836678308265065129474932977025501209100354380788506495413688241762658851641148109174941528765787302277482243535103396621797443322407389364296181671666881860743792742131739909633171907588326159398271125311914926505657964586918408028037575373891751193869535035771393025098325343798574099209463667306750915893514206806299498898338560989690740069303031318678337876947651596875782844259600988642107338255578712715899889778885326527223003880002120706328338395489453741081515357490092918991014869973792538609091478948912095834671980162338180503491500825508299820259380568367493796368839279340519252928050295037417531848060142556759187895048571527070926724081930993920592169072798804912814263056006088170066396407620688893745785830986761998092131318254531043372007661519543067309739383857037284114884852547719570505364900278494018595913472726452307434875730658840543471898635729270506812572601153495881575070994187965398544718587623199774699345685757695202288874472044693236882178077891834890678041457837989853020682544629378137049360429322566034002948601663352617675713450307257527144135846767868826643840200773235858691379180090119624297851433177839862272001173372823662098890757881972226909952945611118306375476373971553874492036866063667432102429073426649435616365906086576678128926472900054004097183059991139710791861989670773138130067516426285803931879595321942558537897936110506425617421187606267004506150524763307604374496375922565522018782655111677788474918233055834586927964102212629881043813378509652282676328156131904053982947922574570440816315296220547718481213062107130800412702363998867408634596660436378770282010359105692228147486073496194694252944073835151946989565973876144993027227084822715652684481136732504940561979614233428317294982735658172963513486796189412545676859895390540448515657165294766962283678135922914868613765782625598065330859387598895827830156978372360192953324790092075681777166643845736500762550467996756591869347330098039452235848332896789765854793643575594894315573302738542286146443219369220287144278968275721933390015864861528220952157568920210188437204453128291767151179698820085772200492241649650132985610483921240347839881871112953887924502745644424343533971713518057146143528120798588433767566006427214357343613472109244623636813054555535313693184026740194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1012750780829875698856381595825367856125509,1339504276001264583296413718627334721574471,156867727846897155285619790820482553424,307092691448566669349492306,209168962190062738281338455,67965401915706865085173050884154458549017485973080,1383031172218759050857157549189352129467994,8475295978069417605732385105961097929688946333,170161386582711716612070689331920836299,10304672454430092307594128318240486,37364448460065624433322706314049456983619545385759171468793631,31436548934595548845857,7258737054930319032703215054626768299963312431201497159461,766335471058165154571340820711782210734738309896902438,4561089899910354545105935049049893383060607338199877949239,51428123584976226135662698354816113388022841063048912126777145,89893100667838849010692786240421176939643150341951,11419326497752872526299352690492658953479853892,10526964531016592735336166520665648224140072774,28272977352877908744125421575360789967779043624191786593623329520832288603,721434484775164745230002183453708497895305502458189661,15578762565830651257188310052378462,127621222939276232028015868278583465824,404843138498626542016066339639785727837417820001171293999212599155,1845485298955040657158925252571899345148228167477296748969096450519737704906561405,270826833519922070271465374,4107749086650341284,2228535091960331296396007839653,231612230420847706772397428643761093279757194785492343617026428976389368387507,11062454679562406106069726843777708912751548343,742388766596917090885002823758625942242266338572933049,6277847117306668229451012333589862883372774325918404351939,307094610071945784262989764,16949949407313177134946674833753652948921915335,16949949409972606939739128171522349564309706696,760343311847343310635700328216408674490791116867016676,210377887775312065143248877,90989227168092827609449826071722797243367774033915,1742394607262351078466955332854769214035964,3451282951439362002971799038395028696036477188180442023170370129795070,307091953200501355758262271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 44409036740813518368181667755237143029912267343264896706250840861276926752653806676827646002325309510726562899884878287567809978255993072546089519328830126731769715462094858629229732305090381044528937323268475727219598899471623031953278484311450829682987138158424991921835794220399462787688527463999259882124293536647007911277070377867920656590820573096176721604810495398086249475897312387663429356057581683091060760798312059395425208395918749451271785174257675371511835662151151434088526562942942604445516706722054836056027896906587475830377640473812965827422035254242531444292821237100312197563295153757524996263004201404653848028783075027424333781597396076800120693684912486858223784852086273978194581778898479006974779097509676637576013390243785693711698523623796010538537889392571810454595493532786994941976827388933691988646850674345276678668830311577393255312178102913681755675787183930307471513342439670643523719887758909622366637166743988666499137487280338580146010563998693800408055369335168092176367719067678874215526365849323749295184316617011993540335360240592463335279765864600963396283496507115986375596467360755443427399768680955887847963708803945774417022619342583365628557335410165562654398906310061039149840005651781505741323591975353824690675129968546024951240270440255573799266322623878710273236294788465745612530087174824863573796320667224570632959384431050902358088069760957195289272421295254228096117451286625046292009355131698592555869717124158419404126216764943173413118948460327514655192723526635908404745829883127779846010969261365176196344583743478957404082737442973807749333219527510923559279907213394784766434567356627901702070904171778293246420896090349871395159157543192910971258756616629120640894243112387132913669702699254063114569597222679307200562797130052923899510422381533722128018744477738668625499501915902936166055922482528784594447663912895680124419346464586536953922446877164845345050301172881890484790370853993332913470337901188866887034703040074440367216345468601120046058014200785138904485767798839203395068061661476390994988211862131382457207050635776933191434313310377772732125541360014210336533622220398279135643184297017814925422133891500727507990389525998918201839219643928116431969552900358363469566111575612319093976493174731339190162104973469214567323616837119326545954180195259848036827386863311856719043952361735619779773562926451979795871192215870349140486944222999882576999415353799191801295230852757320522930555233979304688512683109280313286657315169494351430433246668183903604042677197914438376308163219382410843201595745235744246827929576356576279810008409895232368320364935480247981246735037046191702002825498434642828169337696828507690475757261229378193112716769523354997590544212748647648660093514371327980360502545159654276308527017988786932687870209546285908762776861750775127900136138248361963172320631691911094530142866171251216681786498741830745251858809814767378356092537377731399045945199172454049738394919557651234941)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [252573928226992393678359785033706674177,170161387127454900299126250223387351062,2436490884672980910339377469468,20771653640420924788642602968487969,1137515963823851781248321581241380608136926538708719714,696982703574168036743981425088602657790052,1339503611224888571765492506825836255484006,766338759436849149102906779002655822371532535745124458,3343408606764574898667959273489523721042551408022714506090184398641399,90621309185211467009439730081764455308895964502291,28052040492843786813450533067149305418926600116124889469711181963754150168,11330128920930136681392275797296183123486120221,160191122354913103394606091627203991996,287133369458513521128449748148562958783,28272977338064951832453869744705252862079323680601648932370079045435431407,1742414550712543359723908406505595391973874,249913362488538367544040993772942072308,2387033736476961006795447572981,19428475112958532209510540285450461731741122865424062994102658452682158094399231138303]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 25512880498786853426006766852853062701253464136837473663695563944338140131400555655114039837587488371139423788223004286629548317956347200892684239791003618328497567572314477409325802408912512542835916904156844315393036330814353358711563201739809001860872381953654679595610108385967472036607817067544281101430184393269145535061160797480725353672907493468449313630318879589728619105876878627735490070871085313963393165122535706841360854131150567852682396409717804360273181476717919604785102529742127769687665354221798115243276943918657750004846751718905657969676227731532715247389336138699965950684957795333073494392013573428012373687977211550753036091515822470044967630510726085204103017395734023744449129648518750118782207284889478742907454427186971957793801360426973394389668276570661758616208491205058108509004530335512755185662083720254833315420903387846253522731400647871201749230750857717306512254780372385374930409221216097985309201495755154217171789203175390839140804720125550716766871166667424739619289110676881524937770045141053791555378166375284329337448093961567634652807968168790804424064185179279641700332598739182950406740986005270343201613823817407817748374537404902467640708038575354642004046025550653242467938927083282412321394560444990708909541807443446278665665473283025612479111079527749393453732381814185658619306325729538252497498507161778532172668476074352332168344837965867027796978927615505494254581325064158119195953626541684495147377412213390494500017227018002330507769003347237496698617940726244076611214625191176661757286568231941877102230296129180554560882517409250425354104721831537536133875357394173244014812141229176289082073877527950246074002077656150356423096049853968486216295042826352820908895938419630416362644530920430870983025692384648065793293156870667502919091513689661869647017147507943965835096115640689306380833183607506913474269850930868404193722056266214179744905481566461563823504521407955308064555357313968291670733925838825206569294699602742094416485402847603239961292126622208883885687877686139046731287235041846242453658302593546407316232473843096487290694149163658429965480807547312528961043965915918937790461600057687886903702576106921606091304704578452493813098640994912478594114206642108989310102057993081011892896485048950273898289243806138339718374941214593309360616070055581019469303665232391926237160836400712752395354466980918547117110945721091607146084557651026719568494528117924601808358994363978176052109484998004613545538950264943677386442762407785444108108338615986748207810995916563790548141924892849696491873639667148628772100075485384678276821292779276002847362149630284191848978657176576320830197409574075523782079135226992654240365003162362359483520825717478804655883399168967349811215306592185987185233029097141414253246622483784065637002818569093603216787555442585595891751506900901571335833034176398006277689237665080275281267185898066662788926)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [272039745962226158515558923,7871453871556538602457616564433324692628629041545730005619,5149968560503773434317778457335020084340223800056388895002082245810888,287123632921345231827787419304745278164,421296575981357696350415201710029551256808583566881551122476997471,93181791861715972123826401938674002244741363473266,3451261557469709760904399833643622485970529480348516336861334962346883,3451291178963006815485091521570465436535038903521260631818938302241710,93180185908611199238874700550949470623384944417712,2416716485041508486718146386865,1388493634910905332647233876584204211133379,76533563285883895321944695128009082426757829631265377486052307,6253318211015192367257341265488866489507303059411015703517,573444380491735217488933176634221819083490519083975397000640325531554610409144023983648995578814154054655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20250617219526156808926769852409208233043687908665490411685633313082922998349330795648379597425161630827088694747460874319139787862799113115454152867371007568527843043691688462311338398968766844264951868798095788509242731042348104691721275751414741980640165514936638009260670095675371321502745174871993558377742951109044056051064450644216830936505144284774009144812236227198913150753360586696296324828116496162712985725508994602810818011805790247962284079568935820132191903415548964156068525777327511038297642966534687078133590329514431612743420830738664846741736034044066650560526308788921381881966129771570056511686323218497185031689648674190169533516404505647713369228603037486450441604633010971994458908522891642546875112394331055806926270348912084799080741706208342050863348771329979684811767927145050738943381531565774379631703028804983979553530167865570502021562835803701436593382339160320812583926239911996877650174253305707015093202423212944454739649160641657566241045758308452905715071772228365260546136547046166921655250969560226617314350316242062037330950754105175061518576757091444094264077096211722390560004671986514063808969729526555761773676579374571697908720144814752210563597759788691197811444049607398554771226518542131375489120291451287329496111825269179735395846026151224893514695327552470886836588879574569387387171879098849894395127869378631797102099106424428107142490401337215090163946034051149694531277034081130432483762023432146100172903590000814054218722219446118733658167402914078335823687706042244349708072686389670179709044926958646378341084738826179836685077812153255041794792402486127950068496049475064219202910726240398315548212757659741621285672755645449160696152171148802594545388633510496336031570340403323087387208152193200263161877270396166448361069604733015456763662606662846751569007361002959354972469552770528922156999013177270148223651926020880624346026015954356787149977566786378693228863265824337569468783436587765443020388816283648287499996862790887117786253142910515320695563549737199122762934563222006522544842261719819791624147422729149800152065455959634032377773205830243764212391040215746937333366569988693789874091042308073666241637826858815260371304609517591823981046364106591487053043737871625534069096141145166032574709209971376111145013228695370876304780972839226253354491792726265318253141546305417116935035310180478310086331639295121250179242113930629143754260214874166890078056393201633935568150623549228991383842016524187546899733134406409771074289777243365764532849954221284614598891213886305183903932136089737551705679360330014273535703608815670621618341595646546583567668024660202822178566811696968290289213237248709955070090746001364639443182320573520589828787384503091933102561205026451872973035588731949269543005657185624234437881012908717394902800336357312772887759209498701149032108019072)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4561080914962949933082236639145429298589737837247573728280,51026364404319573831528756115965007078449995381483118831377563,51427804685224328167775293176763338168194958707320826983521445,51428246184619495406771361704530051466755952035814544325385700,766334007460241439458278407918393351741386140540640741,51427804685224328167769839351537630735008025944747794462678502,231612340943149060118074393145592553440202259302546343233848156930486230228479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 22356761510163460792509118123706302914324947988023300422965994754620115276114428788874699728908327987135144371662023221826900768287109258109713792314730156251151015209268888513617878662984487297275034608566304701098145837473429649582058482347892081600305029708417978639565292484120212681503668260523066223791074672776160232900676276127880941517432527073157077478697384206232558373753817897275431443248929092814614112671434953248034206665440254339795721220655138896343711399272960623106194264681317800934140542203882725593663548442480957404765923606769655275721901010672747574930831842956850055019722746281386284467646018810879186503827921101573352394931596918393246133076421840925603448701603602142159719140774085423521450783739905242454091222441752165173568796745263178743877996339547163252696223305461145839921840128866024344317476115059856539320460544058654463385855046171109635928167178037307788414352525594163821459190517345228290556006022133726209128557853378170759004740249034150446030373697846861676991065051462414313442622233268016316203511757914111525577767123475302185237347060678176161158183521778319138726342087088080025418289982762858511412671898802884925521274704093058411297749866143575062084798926352512153755997153641797507683682742007912013573797810210260767758536943084544956265757007224121430845882209486837161588393941355459852772559987665916544431431523775800285569135725737288216097625477539325087989053308612960559097164150256416883107220029247167907957450928116424832744827763740070223148869408974556714547780183286881535639808790013791186596881804365003576131638847479786940332696403570020050321348628304156380661051568703005972475804487598355298264246351399527291080680053252184999940945636791979461191236620208594763106356216581205998185365568600233605901770914245631169136374382374325098318814580863443164020455528119516104007682448960460157296305128913897172245225041488902783103826878281337557680665365363487514359999259929022784904572218764769632692987218024483956797160812567305165988737164997530395541101190333798219409698862610114212654452677592871948867992887994499204296366960154790124799575656307223590658172590072915001156461476078443668423877551681069399409450467361252637618958623816668200080661857526929605313086238916505264784501857618136491863376535481484094361247445202740799836042802571930073595783855336944999267563677586641369885698903773825845062783663045670516942579564550499417913815038830936650766430723606090132358370035100173930869911373311034285341417457305379817025427131419795331694876778643989819114963153739649119012011960315930813977131442828983303797476859441051266359859914554893199207236129181695026118408369206261566968809348858387051079098095465547883002446952021704563986092489901429260459243507996197378491000533944804333181868466824793832406688894912380199972097693349044692233302087656486398717821470937036188170678963472)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535602251027944918289034845725,31436512846421143690782,34831578539479455079968,276877220704646869425495585,19148862829527799146794942837104162,459410260233429169751367203,20203617472906831408853541868871204,160191284693422927431311389523707371045,10304672454427731124352693495111207,35049241881443711800614141754646057,20771653702081897009168485277572650,2466237717670549623838492696109,301058835699517911549025847,2476177510334555939558418128444,309522645665335493895429718,11419010679158300011708093372850123853091741477,80427868191265308566957683848541904680,3723878398533872721526152503082,309521760131525973862293292,298640689669089370341252909,2535592586410618522291388587822,3723878398533872699523302989615,276877220794718876200476464,2507485689739720815438579533273859439361306632011566482574759541546815,20771713132869433826140121267511104,93547479339941957464342724913614840803995840782152,93546855044308287598141147186323999371325408223056,51428270668630285021948830638518784777164421782994391678230517,170161873954794529686333573149851721718,37635879973044040310775,140913258904032528273504486769541554168,391748978775999329863002731423369270594214622872038291913321498565094851747839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30307874472188922338553119251644784486109269962993006505696923654111869424265243614373430816557529600813307282924884599323615677528794080806866663252771479321584771496372962825632499040252963755145674095852590636016568793713397920916590268396267509607351332616027396401860026761740008099994681162121688104621419402362343515175426382148425022223140365997893754527161616202751644953707872403510885640822403026351972728798459004144323509889989723701964901974425300292690968246542378904137869352546677016134466334595007285122127428469214852913859545382246011587593288841123786265758532479729352570995054282475129606608966129296666717136720461353507450944219715177043684786732758151206921367469893600979891678268016183640585871017156560472963321754838824564109282607531272614118031901562031341311217485161117917228524995001232188702053314786452547468131616418140448487373690158679779120017629242051189193630345297838867594358059566823339361375319167772217550584211031945576590026197417254165037989879358707553290944340207683311057742550798123935683250086997089078675689532134461931317488290006800375041927069950851169023388838052962841832050307270164254647087928050266947124533460575825843661846060831977832063203644948308903693510709550770567258052772866050498417743643903302251607453207113578708506760539616289956204735376074974593647965560605119733656279142309769863646121356060876382658558788839579833303924914553756226542750510402774231455256211225598835427904031370570067960904268504606533221520767413124845485249506976940512939979781567129448586231783295731341932340143456389801138059006698926506291081229197751774922209553972347326213483784056238879620442169415235548582468538469856633329228292970697366937606096645679333308219236122179245941184730580139856405608806507951474888602722123559536939566454521927537681012457806741243143929058475438413993708200240844588990361242712588318855553613376346268284318798760317825127919411543885271212815380210279673753080573975266232840771265710499841967987531477316709773714732780986285781614226310893625677385696241680598480952514887405493332712718252757702670317553827839746978981530807101172507031645873333031991627464789458412871390155609816599494340870816014530949881919152024976535340127770860061652831881116235470925944679018156680507478124519086130706897638062494706835965338976686415969238219587631975861917678359118436539138405631946347147153083929347878005894084687445493084539441840077315337592461140110573022206776043567344271567844790377527181101967631312460503019203475741192199260469875167472337258561123462717983004692072946896776925936839308786236386025742808393338813822079343351387095229069660736553795571952114366674106163365320732058437234300388280381223274738742076441946432903688833783241576560165751926300758909542784551067640399081818729089403451112793747864436856651569290477045801969228459983285191548629465927688269103807486953738679814010955155423768350537383761960522797116841869977341798)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766340949593018761247789070918498682935460677746073725,85080734143383199721626390246577938559,37783417923224175550617,10304662507381364878620179015966876,1017791214406333026447228085247235521181757004785000643,27585225986601521151314490605478084,10304702164988673973479291074093253,305886127190346310115270856,291386101679595676981665993,276871021986040802896421068,11419010679158299872945168912790052198973087949,276871464707900745444630735,224886916378535960436416720,291386101679595676981666004,291379607651042804102471893,291378574471227497596199126,224886326010615231134703831,305886127190616791586316506,228514431923297986270339291,305886127190346310115270876,286549217611358059267236065,19148862829527798786462972049236195,305886127190616791586316516,696981373859394421340468467144403874488549,25962752094399687247816815367069929,473926371881774099594027242,479971000979847245467558123,478762075232299007497543916,470299594494996603274600685,3892308362164337709785631596783,1125494378359194433328157062783902245002389020372377842,67965491205812573697534512931294530995254523896057,556772573028699412575942190688822130259652881815478523,67965535818194665686409142396765006610418067546365,152215023827184312238058231641702211839,1137466999638382930136211601776331025327269431433142537,2436557382677474330521583984908,33059411797997385589005,278084522940507660618637588,33945864616761186132247,36749337333016076427544,33797732176031713468697,302267762221753456221331739,3486192698523052831414101713181,2535602256783509215467315274014,23193218732920726727418919639299958806475200528542590840513035116276741093448726913321,680645160330626596670577655255639759167793,1137466999772209186710606040984872131679008686644273462,282921849910806416554008888,11419010679158298942011841518544856216482259262,309521760167585556402053439,309521760131561158234906947,156867484329234935945318383597437919560,33945864616761186132299,276871464707900769067409741,36750364191115850883407,224886916378535984059195728,34536232493510022734163,2416730997464690779610332045653,224886916306436584956633431,213351479175094277213506707967919956314,1393956765138023519500501265801823294071133,301058098604442270134247776,301056475002731208518738276,64482950115791895160666334893808042065158769120012558884905330,37635411622863194136951,696981374102783342633197795423546388783480,37635807906653909361023,10750244246118282175332815113820620463017894280,162185370066125327062785823307210760588,170160738040809432348969311042232787346,291385511113569370430579091,291386101679666080086040981,170160737931882800068513376808650285469,309522645683349901532930462,20771653708127116889447347487842726,301056475146855192687616426,19148892559436278196886993324810670,278086146560290305817256367,31885790102850254590698466442027440,20771653691202302502401962594345396,2535602254422145823450324607413,20771683422316459934362984196907447,20203548128917686153010368929931705,8296557859014615029678726580172141867139146172,2139948091609440739123470255706708730880447,162184477570773288781391493674276037057,960870833930241528621531763756947113148012762298622410,17530454766464538534899468040159903503575065035,2109674713858540388434470314444,20771653635584778229723799777583565,20771653702081897009168452259815886,766340952046400214139028666982603243662439297476010469,3451292826074919148458632679863209397265210554258928218547278377787893,218040857139070556485055193142260319940759173635269334662422630512646910517756,1143472385500641437164250700695809904419327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18445692447095718399645080798521388361927808358022078527543922052592377439094781093427630283086654363289913374966295500141883552290269356147775600098427272754545590787532559380072963756164547475585154200673822805497885049436964184643745759522230100395425447852909841679685098521396701682830940529185519678175555610239293083561675357059276312872155139131878163829252254131277514664987174711755058578960641206142183365940518151137644428922296901925284698911118298392014507566017322112473640116126112265516847088506087518450006219285625741801084962931578758147156325997448402381962782526944969371922432920437336404543801592853505459400215593351784560646938119198930243309736346232758496551274578487856888517155632564173921516710111733967586418308837972945036546871436004225710801779267244219291399776039504330860160841959122963628592713627453264378773820651863133144377327246950428127453017103392316428814660730148647472071775174358490654411635747393828434202756343121832402867937882755402226625512834046684906062584212909518104242148365458882189999935642617548465432891629979119979578513726244541928826049925795635514428424274257210313145298609710986496451315212665343083054856719949401812305281500553450756623852559306253568817637182080120621770261862497426461358191153507907857615627356612817340036126751922323670327358389992340690556681050917729633087131743941525232691694161985466999103543982762242532812885306521781562582630128221955577357372166294578530874848393932478369307309790662814203178738711626616910990910699147832610782556970584471503779671967693085548636209714419548328932712478051926059495708483170072589152941546459770954819521963496462351972697572115306581934048136274362824838357115199179164786693983845536817291827678358180448221604106441123930485384166837257814021134976051808666428674420168526603509499703791486206406324354888448711947071237541762491606421158983181398776926703960560920083126387612567856183892275230224836012045065308249380935150451089768794502828978911411095216739762419415143820939907986610036700240726559830842541731007593630732599732733828697597483308408937003920187901891280947702690092318371787351562575195605686001269119633424231673905322069926670278763632096416745682339349025969788266869935200633548374890396488883391687825441549527263646769059933463499391220323122248265254863821711918883278083788780062069848135016877260249794154819459464560883662468945532883390694074423072589323369799170084631635425083948247078472282081397045201237215396366121942561382523689831015113348486579696678295992120430211014870823338450240061086645354273060050154030584147116067954990430763273816858454605743913724857341451838400002684525108090491041285619005411212118895454723774162102747774716489501869188618953438309646766783916161912822045056174063782617990759197956006406001347363529448645516567829518727849169408070308327619974734733756538466528297611960775519890536745995980775779642553529020687320646851949818288447415161412244645939047899477109067016697092962097196980968282265229986843367420540970555103725777494749274953222332163456386831136018546522447410481842775843467574692167976293613475070576300437103951604710835427245044336752229759267764625851495869472443249622420005583642094166857685789372187645125693628924264503986329964419514767937893910493300769455001346514568270399046251957790517086457038100)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257528651594060106007650900,766338757340562764893411705970127722812677998689297021,85080734083962077393206224299293123200,281713662087026933195383435,20771544752475598761963195398431372,224886326082609053498221198,301056917166045846866567824,308311357527462354112815761,308311358410192070333244050,272039155990685955477283477,20771653682733328456984061904822934,18256010902396004969420202314637976,170160332352994813363775774514342601369,170160494651914740858153498137551774362,133602505511589695784948679987903144606,170160332115310325820982689151447343779,301056917670486388527407780,281711300147112576219423397,20771683422307752566704254169948838,154205539416536866029647496855890043561,170161873746816973651933073543383556778,1225140153967384181483326151516534389678763,2466258271770936576135271359148,20771653708120770632952652003877552,766340949593018761247787981528846260161589508167344835,162183097941019295238760710808203502281,295011108070923909943042762,766316834682181995266202623179550089010061793167319791,7847143486068033136754778439714751738642154353678470783936,93546319559616224410793666079196877315295262188481,6277865074413516374912285042610207756720467814228914250714,6277865074411910704922437622875492210331839597733148009449,3451184211122412819447396828291876417610933506790130383688642818122751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6106556426629144851298840200716521809683085965037836657492712216405641109659286578400728817789342191930933792744954031868312354693684190250185457149454905831442641528540523248130011006732707133263583029604270160344741538168065923179272496092448461290895641101625020824013523003822377477169821369575022434119236513925398580880450611468511834834490438316335695927523328285376290297925380999066990445359541367557875589249236673663057102343923292609975708642311456075990668755203927142232173669920468556453453485002386092361689360190659787606548955053904792146755404079408679064258256342577075925278183779675220803629744642494236453504017695937142292930469589375677382169421386181551657138426347600123917328778673181259890343368019612372483874944797920673157064548267435400373403701955236523491335679942350255794253674568058948497832358148522796182469677938005915999118107535379667170934865599534108752270427848663038183293599121312949565264701361769906896873697052319088333683222571661915874439265557380836005595617763424122103829336652731089220051210467327253276517358615750045951027993267867025999304289914451619949016757571812614150693215119489197811630040898894315777907166315453840552456146713835842690684626489456439185679764132832770664811317056674108510522524048528074497240904202114022512880877664702039196258293059948094206179923982623779209375301201874260439369217471577823113933859420878177917000265600666372584222467371180966634854114869924180987156964875523220616314725757202895820473298386959919613527438701631297927004072669230637931811796120751494101654927756174075580841296894537349792637022066641235037107551595440305414552541257326211386258775572006939012343422230013993575448066268970932388023741778047719626068792981361601417046676209545036046581834172215972042387527298036475993855849057816809547799878770757331727933163647488701271712320008843974141883919927892758565708591670972649204175487528933251907607140726802269300890800242055609304558120473654342587985696982364243232042301510014070874978564369308132607176669116178203514613778314760294863588953731950105665114697624481735310758470557073012164066862608031471879612063207479522095875573422777752519906401436401606262990797383011129892098581508608646667856933045429464186737136195500650131553258674226785167566941543002951637838789961139272355922224574077348508155747221792638844077995828659892999743592467858072254177405614361462633181824022891293745237753580287145461011828514160591848349761901671288892864491616964256583591352382222002356922812924386867735221594585791301391296793499034874202311032603329396391464615738204400145814346540157179725828687325193612490603368104871183007326886729886430249943161462863642109807698970689234812764110702048420650891378277514549709747626176476102955715284194261879333801660268598819016316061719248871242072006575601916297156688783939192657317769764816894945195372869712533323914793649044360175963801450461677331404128484720767099482956329920774595419410374256705408337)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93544535483664793370928681797190184838013417072097,6277856093849724715856735534508341512473189797258618381823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18721971934328335234496777142911883242860238635246660425496480929077229763118920377561700386124309440566740571760827326377835336713936238763470107951853126568148105041092857760798016726745212477121312921685734492240946323116175700072350323598857023745691323909582237385577155525724076225193883848095228491116737913963414575522017443012101809686506473836078119006842744964757747530174991221536058544811960786242395053525451630210822464440681374891410898678103985227917259777062324384081490917732521808766824467906659971857849910153512651734026038161991443599033840530527230850134560747034962327665291124538769631215890821143351009153617605179062071045603442561811586872663900432025712871485856953002899498942297591611867436629425504908633941731821016095052325380521344168380271491357700689358440302914357929557207991101151963009607956879020377515380896648488946763444135955556975888953808397161676849863786152687268689853251987247578100598865882216310391383675308174288786124939807005225032171191486844628883335045143256263051064179657406560310300655634119744216424018267942119484216775315910116485783941647677083135257939502057414081867094085478260388772820785223432405017566870427865414946935684189197648445876682498271370976613829491726871608659811939080345497966154368048261117131963142782664435953220619893255949028419354115146017990128044096975159940233621753578932672830941798938550443215690560895589078821829757588653952955938987502799447307766722220150523532662079818348735323144941697069797376401084703717497198733851204874464705581300075428804080418916619066579121092655220953033549132541211896714088510527883164298406313834333923689597155315050118588140359294947183055624401225093186220665623905461590593347354762784967730109780944557559099146182258940345759232583111952604009531301389012431909563936612435457736252126366116221139497262000533268471362686826678056274653529834814703363448425357009988197155191882018900258200595616036768313602494331505989451764340767197207040230741456888139503798962803319451261110847863770268357788268307662316025718042406520625554865650792240920762928717178844729723678504422063703850855272246107704128910459376732456340633649117601468511642266276032299484584084817781745283063611952323279939944818963320470131527276820998411112153524506281123198298585885235908380465063794994992437744835154652942083632815713794354112687090551644803862190185997027719779878635816586067695411426193714493189286191179760078083672036467903104460162189319054817778724725729253801100012768891624053054331195172257188848761472047713692354482758766440852490011856214997410744238304202670381936104385696595709562776056427517677455081659406864060743044881908583365693215971924925084075796120030583824378213484024062731240917585158776369324711041694042117707586967223353662657283068877707707338)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393922202045690788819066967068701501597475]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 292 s11 9728 (Replay.Compact.unpack 292 9728 36069938610405227096718688392108905046422508360184360785337413857602773265210675413008036130491540018483540467687350663876727361297669547109192032907428183513476864772068757581654667840921706070346465898059919984280939424230813568526223497405182043918398044201440629112706259958332617105158646280500325662814555818166879600620935951333421542143824239620381434012790987831557639664934705031448161169254789726443744268885231340528934224814224388071541373033583492442768678317258441200884841721592575731918175902915134369870619803910319739355759676889485955771635565470436635866694136935643370503514055993394986064512605801690240975279943414269055342720292066759445126281905227410954032907120408265345496917631022247222552608593443656574234297501313830689319839057257339941729735477525313708586140055769062850765875167826556345546013291785720082633273026792037980882004357758232635749649342814313800974954888558262523379462414174763305662978666717338532497303942450375572264024392907695778833591915568846207057131353581371251731233575814547336820892541600508681444636475115299127900398658716057576998690354827096107406814401714566807136437417696975191962377002022674335530496025965891803958886848425942689325357898768903795018492269294544034924810580838049970382357201368652513726985975627496046838919209925412612622800037895554736674791632679451419798380069485376946237788572352440955462212930891563493496529548657771706922826906345863487601458200561584647388186493604848069715949360048331705419786269134420924371571004282640397057181347181360506567450519299048098855682928)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195424465962404553586946551259329496344602728185952578312339456 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10019
  rw [show get s12 10019 = 115792089237316195424465962404553586946551259329496344602728185952578312339456 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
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
  have bit8 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195424465962404553586946551259329496344602728185952578312339456 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=56 ∨ i=58 ∨ i=65 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195424465962404553586946551259329496344602728185952578312339456 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195424465962404553586946551259329496344602728185952578312339456 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195424465962404553586946551259329496344602728185952578312339456 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=56 ∨ i.val=58 ∨ i.val=65 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
